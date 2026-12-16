import WellNestedWordProblem.FiniteCyclicHierarchy.Descent
import WellNestedWordProblem.FiniteCyclicHierarchy.Termination

/-! Finite cyclic accessibility for finitely generated torsion-free
groups with a four-point hyperbolic word metric. -/

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.FiniteCyclicHierarchy

theorem _root_.WellNestedWordProblem.FiniteCyclicHierarchy.exists_of_fourPoint_of_torsionFree : FiniteCyclicHierarchy.Existence := by
  classical
  intro G inst fg T ev m C fourPoint tf
  by_contra bad
  let first : BadModel G :=
    { H := G, group := inst, fg := fg, toRoot := MonoidHom.id G, injective := fun _ _ h => h,
      P := ActionComplex.rips m C fourPoint, bad := bad }
  have someModel : ∃ n : ℕ, ∃ A : BadModel G, A.count = n := ⟨first.count, first, rfl⟩
  obtain ⟨A, number⟩ := Nat.find_spec someModel
  have least (B : BadModel G) : A.count ≤ B.count :=
    number.symm ▸ Nat.find_min' someModel (show ∃ X : BadModel G, X.count = B.count from ⟨B, rfl⟩)
  let D := directionsOfFourPoint m C fourPoint tf
  obtain ⟨N⟩ := A.normalize tf least
  let State := {X : BadModel G // Normalized X.P ∧ X.count = A.count}
  let step (X : State) := ((X.val).descend tf D X.property.1
    (fun B => X.property.2.symm ▸ least B)).some
  let chain : ℕ → State := Nat.rec ⟨N.target, N.normalized, N.sameCount⟩
    (fun _ X => ⟨(step X).target, (step X).normalized, (step X).sameCount.trans X.property.2⟩)
  exact BadModel.no_infinite_descent (fun n => (chain n).val)
    (fun n => (step (chain n)).move) (fun n => (step (chain n)).loses)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.exists_of_fourPoint_of_torsionFree
