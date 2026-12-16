import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexCarrierBanks

/-! Intersections of a finite nonempty family of carriers have
a finite orbit bank for the intersection of their deck groups. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W]

def HasOrbitBank (P : Subgroup G) (A : Set W) : Prop :=
  ∃ (J : Type) (_ : Finite J) (u : J→W), orbitBank P u=A

theorem enlarge_orbit_bank_group {P Q : Subgroup G} {A : Set W}
    (le : P≤Q) (keeps : ∀ q∈Q, ∀ x∈A, q • x∈A)
    (bank : HasOrbitBank P A) : HasOrbitBank Q A := by
  obtain ⟨I,finite,u,read⟩ := bank
  have inA (i : I) : u i∈A := read ▸ ⟨i,1,one_smul _ _⟩
  refine ⟨I,finite,u,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    exact keeps g.val g.property _ (inA i)
  · intro x hx
    obtain ⟨i,g,move⟩ := read.symm ▸ hx
    exact ⟨i,⟨g.val,le g.property⟩,move⟩

theorem restrict_orbit_bank_group (P N : Subgroup G) [N.FiniteIndex] (A : Set W)
    (bank : HasOrbitBank P A) : HasOrbitBank (P⊓N) A := by
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  obtain ⟨F,fF,v,read'⟩ := finite_index_carrier_orbit_bank P N u
  exact ⟨F,fF,v,read'.trans read⟩

theorem finite_family_orbit_bank_intersection [Finite I] [Nonempty I]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : I→Subgroup G) (A : I→Set W) (local_ : ∀ i, HasOrbitBank (P i) (A i)) :
    HasOrbitBank (⨅ i, P i) (⋂ i, A i) := by
  classical
  choose J fin u read using local_
  let _ : ∀ i, Finite (J i) := fin
  let F := {t : (∀ i, J i) // ∃ x : W, ∀ i, ∃ g : P i, g.val • u i (t i)=x}
  have fits (t : F) : ∃ x : W, ∀ i, ∃ g : P i, g.val • u i (t.val i)=x := t.property
  choose v points using fits
  let H := ⨅ i, P i
  refine ⟨F,inferInstance,v,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,g,rfl⟩
    refine Set.mem_iInter.mpr (fun i => ?_)
    obtain ⟨p,move⟩ := points t i
    have inside : g.val∈P i := (iInf_le P i : H≤P i) g.property
    rw [←read i]
    exact ⟨t.val i,⟨g.val*p.val,(P i).mul_mem inside p.property⟩,by rw [mul_smul,move]⟩
  · intro x hx
    have localMoves (i : I) : ∃ j : J i, ∃ g : P i, g.val • u i j=x := by
      change x∈orbitBank (P i) (u i)
      rw [read i]
      exact Set.mem_iInter.mp hx i
    choose j a from_ using localMoves
    let t : F := ⟨j,x,fun i => ⟨a i,from_ i⟩⟩
    choose b towards using points t
    let h (i : I) := (a i).val*(b i).val⁻¹
    have translates (i : I) : h i • v t=x := by
      rw [←towards i]
      change ((a i).val*(b i).val⁻¹) • ((b i).val • u i (j i))=x
      rw [mul_smul,inv_smul_smul]
      exact from_ i
    let i₀ : I := Classical.choice inferInstance
    have same (i : I) : h i₀=h i := free (v t) _ _ ((translates i₀).trans (translates i).symm)
    have member : h i₀∈H := by
      refine Subgroup.mem_iInf.mpr (fun i => ?_)
      rw [same i]
      exact (P i).mul_mem (a i).property ((P i).inv_mem (b i).property)
    exact ⟨t,⟨h i₀,member⟩,translates i₀⟩

theorem finite_family_intersection_has_carrier_bank [Finite I] [Nonempty I]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (A : I→Set W) (known : ∀ i, HasOrbitBank (MulAction.stabilizer G (A i)) (A i)) :
    HasOrbitBank (MulAction.stabilizer G (⋂ i, A i)) (⋂ i, A i) := by
  have smaller : (⨅ i, MulAction.stabilizer G (A i))≤MulAction.stabilizer G (⋂ i, A i) := by
    intro g hg
    have individual := Subgroup.mem_iInf.mp hg
    have fixed (i : I) : g • A i=A i := individual i
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact Set.mem_iInter.mpr (fun i => fixed i ▸ Set.smul_mem_smul_set (Set.mem_iInter.mp hx i))
    · intro x hx
      have hin (i : I) : g⁻¹ • x∈A i := by
        have inv : g⁻¹ • A i=A i := (MulAction.stabilizer G (A i)).inv_mem (individual i)
        exact inv ▸ Set.smul_mem_smul_set (Set.mem_iInter.mp hx i)
      exact ⟨g⁻¹ • x,Set.mem_iInter.mpr hin,smul_inv_smul g x⟩
  apply enlarge_orbit_bank_group smaller ?_ (finite_family_orbit_bank_intersection free _ _ known)
  intro g fixed x hx
  have eq : g • (⋂ i, A i)=(⋂ i, A i) := fixed
  exact eq ▸ Set.smul_mem_smul_set hx

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_family_orbit_bank_intersection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_family_intersection_has_carrier_bank
