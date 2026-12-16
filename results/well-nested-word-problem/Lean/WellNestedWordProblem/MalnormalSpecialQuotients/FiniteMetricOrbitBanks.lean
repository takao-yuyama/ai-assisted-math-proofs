import WellNestedWordProblem.MalnormalSpecialQuotients.CocompactTurnPoints
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! Finitely many orbits give finite banks of sites and uniform
metric bounds for equivariant families of nonempty supports. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {G U V W : Type} [Group G] [MulAction G U] [MulAction G V] [MulAction G W]

theorem orbit_bank_of_finite_orbits [Finite (Orbit G U)] :
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set U) := by
  refine ⟨Orbit G U,inferInstance,Quotient.out,Set.eq_univ_of_forall ?_⟩
  intro x
  let c := point G x
  obtain ⟨g,read⟩ := Quotient.exact (Quotient.out_eq c).symm
  exact ⟨c,⟨g,Subgroup.mem_top _⟩,read⟩

theorem finite_orbits_of_orbit_bank (bank : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set U)) :
    Finite (Orbit G U) := by
  obtain ⟨I,finite,u,reads⟩ := bank
  let _ : Finite I := finite
  apply Finite.of_surjective (point G ∘ u)
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨i,g,rfl⟩ := reads.symm ▸ Set.mem_univ x
  exact ⟨i,(orbit_move g.val (u i)).symm⟩

theorem uniformly_near_equivariant_support [Finite (Orbit G U)] (D : Distance V)
    (iso : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (site : U → V) (siteMoves : ∀ (g : G) u,site (g • u)=g • site u)
    (label : U → W) (labelMoves : ∀ (g : G) u,label (g • u)=g • label u)
    (support : W → Set V) (move : ∀ (g : G) w y,y∈support w → g • y∈support (g • w))
    (witness : ∀ u,(support (label u)).Nonempty) :
    ∃ R : ℕ,∀ u,∃ y∈support (label u),D.d (site u) y≤R := by
  classical
  let _ := Fintype.ofFinite (Orbit G U)
  let near (q : Orbit G U) := (witness q.out).choose
  let r (q : Orbit G U) := D.d (site q.out) (near q)
  refine ⟨Finset.univ.sup r,?_⟩
  intro u
  let q := point G u
  obtain ⟨g,read⟩ := Quotient.exact (Quotient.out_eq q).symm
  refine ⟨g • near q,?_ ,?_⟩
  · rw [←read,labelMoves]
    exact move g _ _ (witness q.out).choose_spec
  · rw [←read,siteMoves,iso]
    exact Finset.le_sup (f:=r) (Finset.mem_univ q)

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.uniformly_near_equivariant_support
