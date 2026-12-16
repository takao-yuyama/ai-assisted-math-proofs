import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! A bound on intrinsic growth, with constants and degree allowed to
depend on the finite subset, removes the final term of the one-cut
iteration. All constants in the result come from the one-cut inequality. -/
namespace WellNestedWordProblem.GrowthIteration

theorem dominates {v : ℝ} (hv : 1<v) (a b : ℝ) (a0 : 0≤a) (b0 : 0≤b) :
    ∃ j : Nat, a*b^j<v^(2^j) := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (max a b) hv
  let n := t+1
  let j := 2*n
  have length : t*(j+1) ≤ 2^j := by
    have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul n
    change t*(2*n+1)≤2^(2*n)
    apply (show t*(2*n+1) ≤ 2*n^2+1 by dsimp [n]; nlinarith).trans h
  have va := (le_max_left a b).trans_lt ht
  have vb := (le_max_right a b).trans_lt ht
  have pos := pow_pos (zero_lt_one.trans hv) t
  refine ⟨j,?_⟩
  calc
    a*b^j ≤ a*(v^t)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 vb.le _) a0
    _ < v^t*(v^t)^j := mul_lt_mul_of_pos_right va (pow_pos pos _)
    _ = v^(t*(j+1)) := by rw [pow_mul v t (j+1),pow_succ' (v^t) j]
    _ ≤ _ := pow_le_pow_right₀ hv.le length

theorem bounded_squaring (f : Nat→ℝ) (pos : ∀j,0≤f j)
    (square : ∀j,f j^2≤f (j+1))
    (upper : ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ ∀j,f j≤a*b^j) : f 0≤1 := by
  by_contra! big
  obtain ⟨a,b,a0,b0,bound⟩ := upper
  obtain ⟨j,high⟩ := dominates big a b a0 b0
  have lower (i : Nat) : f 0^(2^i) ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (pos 0) _) ih 2).trans (square i)
  exact high.not_ge ((lower j).trans (bound j))

theorem dyadic (f : Nat→ℝ) {c r : ℝ} (c1 : 1≤c) (r1 : 1≤r) (positive : ∀j,0≤f j)
    (recurrence : ∀j,f j^2 ≤ (c*r^j)*f (j+1))
    (upper : ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ ∀j,f j≤a*b^j) : f 0 ≤ c*r := by
  let g (j : Nat) := c*r^(j+1)
  have cp := zero_lt_one.trans_le c1
  have rp := zero_lt_one.trans_le r1
  have g1 (j : Nat) : 1≤g j := one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ r1)
  have identity (j : Nat) : g j^2 = (c*r^j)*g (j+1) := by dsimp [g]; simp only [pow_succ]; ring
  let h := fun j => f j/g j
  have normed : h 0 ≤ 1 := by
    apply bounded_squaring
    · intro j; exact div_nonneg (positive _) (zero_le_one.trans (g1 _))
    · intro j
      dsimp only [h]
      rw [div_pow,div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le (g1 _)) _) (zero_lt_one.trans_le (g1 _)),identity]
      calc
        _ ≤ ((c*r^j)*f (j+1))*g (j+1) := mul_le_mul_of_nonneg_right (recurrence j) (zero_le_one.trans (g1 _))
        _ = _ := by ring
    · obtain ⟨a,b,a0,b0,bounds⟩ := upper
      exact ⟨a,b,a0,b0,fun j => (div_le_self (positive j) (g1 j)).trans (bounds j)⟩
  simpa [g] using (div_le_one (zero_lt_one.trans_le (g1 0))).mp normed

#print axioms dyadic
end WellNestedWordProblem.GrowthIteration
