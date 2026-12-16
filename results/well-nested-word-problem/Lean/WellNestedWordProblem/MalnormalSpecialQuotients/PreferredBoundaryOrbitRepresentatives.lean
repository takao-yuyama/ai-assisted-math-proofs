import WellNestedWordProblem.MalnormalSpecialQuotients.UniqueOrbitRepresentatives
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! A chosen elevation and finitely many other representatives
cover all the elevations of each boundary in a finite cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise

variable {G V : Type} [Group G] [MulAction G V]

theorem finite_boundary_orbits_away_from_preferred {H : Subgroup G}
    {S : Set V} (bank : HasOrbitBank H S) (p : V) :
    ∃ (I : Type) (_ : Finite I) (d : I → V),
      (∀ i, d i∈S ∧ d i∉MulAction.orbit H p) ∧
      ∀ x∈S, x∈MulAction.orbit H p ∨ ∃ (i : I) (h : H), h.val • d i=x := by
  obtain ⟨J,fJ,a,read⟩ := bank
  let _ : Finite J := fJ
  let I := {i : J // a i∉MulAction.orbit H p}
  have original (i : J) : a i∈S := read ▸ ⟨i,1,one_smul _ _⟩
  refine ⟨I,inferInstance,fun i=>a i.val,fun i=>⟨original i.val,i.property⟩,?_⟩
  intro x hx
  by_cases preferred : x∈MulAction.orbit H p
  · exact .inl preferred
  · obtain ⟨i,h,reads⟩ := read.symm ▸ hx
    have outside : a i∉MulAction.orbit H p := by
      rintro ⟨k,eq⟩
      change k.val • p=a i at eq
      exact preferred ⟨h*k,by change (h.val*k.val) • p=x; rw [mul_smul,eq,reads]⟩
    exact .inr ⟨⟨i,outside⟩,h,reads⟩

theorem subgroup_carrier_stabilizer_of_equivariant_injective
    {W : Type} [MulAction G W] (f : V → Set W)
    (natural : ∀ (g : G) (x : V), f (g • x)=g • f x) (injective : Function.Injective f) (x : V) :
    MulAction.stabilizer G (f x) = MulAction.stabilizer G x := by
  ext g
  change g • f x=f x ↔ g • x=x
  rw [←natural,injective.eq_iff]

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_boundary_orbits_away_from_preferred
