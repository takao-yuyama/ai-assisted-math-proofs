import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantPreimageBanks

/-! For an equivariant map from a set with finitely many orbits,
each fibre has finitely many orbits under its target stabilizer.
An equivariant image also carries its finite orbit bank forward. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

theorem equivariant_image_orbit_bank {K : Subgroup G} {A : Set X} (bank : HasOrbitBank K A)
    (f : X→Y) (move : ∀ (g : G) (x : X),f (g • x)=g • f x) : HasOrbitBank K (f '' A) := by
  obtain ⟨I,finite,u,reps⟩ := bank
  refine ⟨I,finite,f ∘ u,?_⟩
  rw [←reps]
  ext y
  constructor
  · rintro ⟨i,g,rfl⟩
    exact ⟨g.val • u i,⟨i,g,rfl⟩,move g.val (u i)⟩
  · rintro ⟨x,⟨i,g,rfl⟩,rfl⟩
    exact ⟨i,g,(move g.val (u i)).symm⟩

theorem equivariant_fiber_orbit_bank (source : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set X))
    (f : X→Y) (move : ∀ (g : G) (x : X),f (g • x)=g • f x) (y : Y) :
    HasOrbitBank (MulAction.stabilizer G y) {x | f x=y} := by
  classical
  let U := {x | f x=y}
  by_cases inhabited : U.Nonempty
  · have translate (g : G) (fix : g • y=y) : g • U=U := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        change f v=y at hv
        change f (g • v)=y
        rw [move,hv,fix]
      · intro hx
        refine ⟨g⁻¹ • x,?_,smul_inv_smul g x⟩
        change f (g⁻¹ • x)=y
        rw [move,show f x=y from hx]
        exact (congrArg (g⁻¹ • ·) fix.symm).trans (inv_smul_smul g y)
    have same : MulAction.stabilizer G U=MulAction.stabilizer G y := by
      ext g
      change (g • U=U) ↔ g • y=y
      refine ⟨fun perm=>?_,translate g⟩
      obtain ⟨x,hx⟩ := inhabited
      have into : g • x∈U := perm ▸ Set.smul_mem_smul_set hx
      change f (g • x)=y at into
      rwa [move,show f x=y from hx] at into
    have keeps (g : G) (_ : g∈(⊤ : Subgroup G)) (x : X) (atX : x∈U) (atMove : g • x∈U) :
        g • U=U := by
      apply translate
      change f (g • x)=y at atMove
      rwa [move,show f x=y from atX] at atMove
    have out := orbit_bank_of_connected_region source (Set.subset_univ U) keeps
    rwa [top_inf_eq,same] at out
  · have empty : U=∅ := Set.not_nonempty_iff_eq_empty.mp inhabited
    change HasOrbitBank (MulAction.stabilizer G y) U
    rw [empty]
    exact ⟨Empty,inferInstance,Empty.elim,Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨i,_,_⟩=>i.elim)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.equivariant_fiber_orbit_bank
