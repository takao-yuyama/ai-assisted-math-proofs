import WNExchangeBox
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Split an independent sample field at an arbitrary coordinate after a
grammar record has selected that coordinate. All other fields keep their
joint conditional values in the rectangle argument. -/
namespace WellNestedWordProblem.Exchange.IndependentField
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Probability
variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]

noncomputable def pi [DecidableEq J] (p : J→Law X) : Law (J→X) where
  atom z := ∏ j,(p j).atom (z j)
  nonneg z := Finset.prod_nonneg (fun _ _ => (p _).nonneg _)
  total := by rw [←Fintype.prod_sum]; simp [Law.total]

theorem sparse [DecidableEq J] (p : J→Law X) (k : J) (z : J→X) :
    (pi p).atom z=(p k).atom (z k) * (pi (fun j : {i // i≠k} => p j)).atom (fun j => z j) := by
  change (∏ j,(p j).atom (z j)) = _ * ∏ j : {i // i≠k},(p j).atom (z j)
  rw [Fintype.prod_eq_mul_prod_compl k]
  congr 1
  exact Finset.prod_subtype _ (by simp) _

theorem split [DecidableEq J] (p : J→Law X) (k : J) (f : (J→X)→ℝ) :
    (pi p).avg f=(p k).avg (fun x => (pi (fun j : {i // i≠k} => p j)).avg
      (fun other => f ((Equiv.funSplitAt k X).symm (x,other)))) := by
  let e := Equiv.funSplitAt k X
  let q := (p k).prod (pi (fun j : {i // i≠k} => p j))
  have h (z : J→X) : (pi p).atom z=q.atom (e z) := sparse p k z
  change _ = (p k).avg (fun x => (pi (fun j : {i // i≠k} => p j)).avg (fun other => (fun a => f (e.symm a)) (x,other)))
  rw [←avg_prod (p k) (pi (fun j : {i // i≠k} => p j)) (fun a => f (e.symm a))]
  change (∑ z,(pi p).atom z*f z)=∑ a,q.atom a * f (e.symm a)
  exact Fintype.sum_equiv e _ _ (fun z => by simp [h])

theorem split_other_first [DecidableEq J] (p : J→Law X) (k : J) (f : (J→X)→ℝ) :
    (pi p).avg f=(pi (fun j : {i // i≠k} => p j)).avg (fun other => (p k).avg
      (fun x => f ((Equiv.funSplitAt k X).symm (x,other)))) := by
  rw [split]
  exact mean_swap .. 

/-- A degree-L product donor at a selected index keeps its full original
law after fixing the two auxiliary samples and every other column. -/
theorem three_fields {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : A→Law X) (q : B→Law Y) (i : A) (j : B) (f : (A→X)→(B→Y)→ℝ) :
    (pi p).avg (fun a => (pi q).avg (f a)) =
    (pi (fun a : {k // k≠i} => p a)).avg (fun ap =>
      (pi (fun b : {k // k≠j} => q b)).avg (fun bp =>
        (p i).avg (fun x => (q j).avg (fun y =>
          f ((Equiv.funSplitAt i X).symm (x,ap)) ((Equiv.funSplitAt j Y).symm (y,bp)))))) := by
  rw [split_other_first p i]
  congr 1; funext ap
  have eq (x) := split_other_first q j (f ((Equiv.funSplitAt i X).symm (x,ap)))
  simp_rw [eq]
  exact mean_swap ..

#print axioms three_fields
end WellNestedWordProblem.Exchange.IndependentField
