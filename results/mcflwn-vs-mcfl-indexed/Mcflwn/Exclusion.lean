import Mcflwn.Selector
import Mathlib.Analysis.SpecificLimits.Normed

namespace Mcflwn

open WellNestedMCFG

private theorem exists_mul_pow_lt_two_pow (B k : ℕ) : ∃ n : ℕ, 0 < n ∧ B * n^k < 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).const_mul (B : ℝ)
  rw [mul_zero] at h
  obtain ⟨n,hn,hlt⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (h.eventually_lt_const (show (0:ℝ) < 1 by norm_num))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hlt
  exact ⟨n,hn,by exact_mod_cast hlt⟩

/-- No finite well-nested grammar, regardless of dimension or rank, generates the copy language. -/
theorem not_isWellNestedMCFL_copyLanguage : ¬ IsWellNestedMCFL copyLanguage := by
  rintro ⟨s,G,hn,hG⟩
  obtain ⟨B,hB⟩ := exists_leaves_le_card_label_mul hn hG
  let m := Finset.univ.sup G.arity
  have hm (A : Fin (s+1)) : G.arity A ≤ m := Finset.le_sup (Finset.mem_univ A)
  let C := Fintype.card (Fin (s+1)) * (40*40)^m * B
  obtain ⟨n,hn',hlt⟩ := exists_mul_pow_lt_two_pow C (4*m)
  have h := hB _ Selector.step (Selector.start n) n (by rw [hG]; exact Selector.eq_double_perfectWord_of_evalFrom_eq hn')
  have hcard := card_label_le (Q := Selector.State n) G hm
  have hq := Selector.card_state_le n hn'
  have bound : leaves (double (perfectWord n)) ≤ C * n^(4*m) := by
    refine h.trans ((Nat.mul_le_mul_right B (hcard.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul hq hq) m)))).trans ?_)
    unfold C
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]
    exact le_of_eq (by ring)
  simp [double] at bound
  omega

end Mcflwn
