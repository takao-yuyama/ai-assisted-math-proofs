import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Abs

/-!
# Discrete masks for two-letter words
-/
namespace Edt0lWordProblem

/-- A chain of exposed positions with bounded increments, bounded imbalance,
and a bounded number of intervals. -/
structure Masks (w : List Bool) (C D r : ℕ) where
  seen : ℕ → Finset ℕ
  empty : seen 0 = ∅
  full : ∃ t, seen t = Finset.range w.length
  mono : Monotone seen
  sub : ∀ t, seen t ⊆ Finset.range w.length
  step : ∀ t, (seen (t+1)).card ≤ (seen t).card + D
  balance : ∀ t, |2 * (((seen t).filter fun i => w[i]? = some true).card : ℤ) -
    (seen t).card| ≤ (C : ℤ)
  intervals : ∀ t, ∃ v : List (ℕ × ℕ), v.length ≤ r ∧
    (∀ e ∈ v, e.1 ≤ e.2 ∧ e.2 ≤ w.length) ∧ v.Pairwise (fun e f => e.2 ≤ f.1) ∧
    ∀ p, p ∈ seen t ↔ ∃ e ∈ v, e.1 ≤ p ∧ p < e.2

/-- Uniform mask bounds for all balanced words. -/
def Masked : Prop := ∃ C D r : ℕ, ∀ w : List Bool,
  2 * w.count true = w.length → Nonempty (Masks w C D r)

end Edt0lWordProblem
