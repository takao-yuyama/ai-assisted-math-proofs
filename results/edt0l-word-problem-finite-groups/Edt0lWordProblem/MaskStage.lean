import Edt0lWordProblem.Mask
import Edt0lWordProblem.WordApproximation

/-!
# Choosing an actual stage of a finite sweep at a prescribed fraction
-/
namespace Edt0lWordProblem.Masks

open Set

variable {F : ℝ → ℝ} {N C D r : ℕ} (m : Masks (sampledWord F N) C D r)

theorem near_card (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k, t ≤ ((m.seen k).card : ℝ) / N ∧ ((m.seen k).card : ℝ) / N ≤ t + D / (N:ℝ) := by
  classical
  have pos : 0 < (N:ℝ) := by positivity
  have ex : ∃ k, t ≤ ((m.seen k).card : ℝ) / N := by
    obtain ⟨k,e⟩ := m.full
    exact ⟨k, by rw [e,Finset.card_range,sampledWord_length, div_self pos.ne']; exact ht.2⟩
  have first := Nat.find_spec ex
  have before := fun {j} => Nat.find_min ex (m := j)
  generalize Nat.find ex = k at first before
  refine ⟨k,first,?_⟩
  cases k with
  | zero =>
    rw [m.empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact add_nonneg ht.1 (by positivity)
  | succ k =>
    have early := lt_of_not_ge (before (Nat.lt_succ_self k))
    have step : ((m.seen (k+1)).card : ℝ) ≤ (m.seen k).card + (D : ℝ) := by
      exact_mod_cast m.step k
    calc
      _ ≤ ((m.seen k).card + (D : ℝ)) / N := div_le_div_of_nonneg_right step pos.le
      _ ≤ _ := by rw [add_div]; exact add_le_add_left early.le _

theorem fraction_balance (hN : 0 < N) (k : ℕ) :
    |2 * (((m.seen k).filter fun i => sampledColor F N i).card : ℝ) / N -
      (m.seen k).card / (N:ℝ)| ≤ C / (N:ℝ) := by
  have b := m.balance k
  have sub : m.seen k ⊆ Finset.range N := by simpa using m.sub k
  rw [filter_sampledWord_getElem? sub] at b
  have pos : 0 < (N:ℝ) := by positivity
  rw [← sub_div, abs_div, abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  exact_mod_cast b

theorem fraction_estimate {x t n c d r z a : ℝ}
    (hn : 0 < n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (lo : t ≤ x / n) (hi : x / n ≤ t + d/n)
    (b : |2 * a / n - x / n| ≤ c / n)
    (f : |z - a / n| ≤ 2 * r / n) :
    |z - t/2| ≤ (2 * r + c + d) / n := by
  have := div_nonneg hc hn.le
  have := div_nonneg hd hn.le
  rw [mul_div_assoc, abs_le] at b
  rw [abs_le] at f
  rw [abs_le, add_div, add_div]
  constructor <;> linarith

end Edt0lWordProblem.Masks
