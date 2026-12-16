import WNExchangeBox
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Prod

namespace WellNestedWordProblem.Exchange.Bipartition
open WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Box

variable {K U : Type} [Fintype K] [DecidableEq K] [Fintype U]

def Good (side : K → Prop) (rel : U → U → Prop) (z : K → U) : Prop :=
  ∀ i : {i // side i}, ∀ j : {j // ¬side j}, rel (z i) (z j)

instance instDecidableGoodOfDecidablePredOfDecidableRel (side : K → Prop) [DecidablePred side] (rel : U → U → Prop)
    [DecidableRel rel] (z : K → U) : Decidable (Good side rel z) :=
  inferInstanceAs (Decidable (∀ i : {i // side i}, ∀ j : {j // ¬side j}, rel (z i) (z j)))

/-- On an arbitrary partition of the coordinates, the probability that all
cross pairs pass their test is at least the probability of one independently
drawn pair raised to the size of the bipartite edge set. -/
theorem complete (side : K → Prop) [DecidablePred side] (rel : U → U → Prop)
    [DecidableRel rel] (a b : Law U) :
    let probability := a.avg (fun x => b.avg (fun y => if rel x y then 1 else 0))
    let w := fun i => if side i then a.atom else b.atom
    let count := Fintype.card {i // side i} * Fintype.card {i // ¬side i}
    probability ^ count ≤
      ∑ z : K → U, if Good side rel z then ∏ i, w i (z i) else 0 := by
  classical
  intro probability w count
  let A := {i // side i}
  let B := {i // ¬side i}
  let score (x y : U) : ℝ := if rel x y then 1 else 0
  let e := Equiv.piEquivPiSubtypeProd side (fun _ => U)
  let term (q : (A → U) × (B → U)) : ℝ :=
    if ∀ i j, rel (q.1 i) (q.2 j) then independent A a.atom q.1 * independent B b.atom q.2 else 0
  have esum (z : K → U) : term (e z) = if Good side rel z then ∏ i, w i (z i) else 0 := by
    have split := Fintype.prod_subtype_mul_prod_subtype side (fun i => w i (z i))
    unfold term
    by_cases good : Good side rel z
    · have yes : ∀ i j, rel ((e z).1 i) ((e z).2 j) := good
      rw [ite_eq_left good,ite_eq_left yes]
      have wtA (j : A) : w j.val = a.atom := by simp [w,j.property]
      have wtB (j : B) : w j.val = b.atom := by simp [w,j.property]
      convert! (by simpa only [wtA,wtB] using split :
        (∏ j : A, a.atom (z j)) * (∏ j : B, b.atom (z j)) = ∏ i, w i (z i)) using 1
    · have no : ¬ ∀ i j, rel ((e z).1 i) ((e z).2 j) := good
      rw [ite_eq_right good,ite_eq_right no]
  have h := bipartite_index A B a.atom b.atom score a.nonneg b.nonneg a.total
    (fun x y => by dsimp [score]; split <;> norm_num) b.total
  calc
    probability ^ count ≤ _ := h
    _ = ∑ q, term q := by
      rw [Fintype.sum_prod_type]; unfold mean
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      simp only [score,Fintype.prod_boole,term]
      by_cases all : ∀ i j, rel (x i) (y j)
      · simp [all]
      · have no : ¬∀ j i, rel (x i) (y j) := fun cc => all (fun i j => cc j i)
        obtain ⟨j,hj⟩ := Classical.not_forall.mp no
        have zero : (∏ k : B, if ∀ i, rel (x i) (y k) then (1:ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        simp [all,zero]
    _ = ∑ z, term (e z) := (e.sum_comp term).symm
    _ = _ := Finset.sum_congr rfl (fun z _ => esum z)

#print axioms complete
end WellNestedWordProblem.Exchange.Bipartition
