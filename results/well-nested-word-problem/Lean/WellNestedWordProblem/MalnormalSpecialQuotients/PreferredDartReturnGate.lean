import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleReturnData

/-! Decide whether a conjugated edge is in the preferred
elevation by its actual incidence orbit. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open scoped Pointwise

variable {A H D I : Type} [Group A] [Group H] [MulAction A D]

theorem all_other_returns_from_preferred_dart_avoidance
    (f : I→H→*A) (d : I→D) (K B W : I→Subgroup A)
    (stabilizer : ∀ i,(f i).range=MulAction.stabilizer A (d i))
    (disjoint : ∀ i j (a : A), a • d j=d i → i=j)
    (controls : ∀ i (r : D) (a : A), a • r=r → a∈B i →
      (∀ k∈K i, k • r≠d i) → a∈W i) :
    ∀ i j g, ¬(i=j ∧ g∈(K i : Set A)*(f j).range) →
      ∀ x : H, g*f j x*g⁻¹∈B i → g*f j x*g⁻¹∈W i := by
  intro i j g outside x ready
  have h : f j x • d j=d j := by
    change f j x∈MulAction.stabilizer A (d j)
    rw [←stabilizer]
    exact ⟨x,rfl⟩
  have fixes : (g*f j x*g⁻¹) • (g • d j)=g • d j := by
    rw [mul_smul,mul_smul,inv_smul_smul,h]
  apply controls i (g • d j) _ fixes ready
  intro k hk same
  have move : (k*g) • d j=d i := (mul_smul ..).trans same
  have eq := disjoint i j (k*g) move
  subst j
  have belongs : k*g∈(f i).range := by
    rw [stabilizer]
    exact move
  exact outside ⟨rfl,Set.mem_mul.mpr ⟨k⁻¹,(K i).inv_mem hk,k*g,belongs,inv_mul_cancel_left _ _⟩⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.all_other_returns_from_preferred_dart_avoidance
