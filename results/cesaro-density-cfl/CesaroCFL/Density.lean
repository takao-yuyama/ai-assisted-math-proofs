import CesaroCFL.Definitions
import CesaroCFL.Mass
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Cesàro density and the normalized geometrically weighted word count. -/

namespace CesaroCFL

open Finset Filter
open scoped BigOperators Topology ENNReal
open Classical

variable {α : Type*}

lemma countWords_le [Fintype α] (L : Language α) (n : ℕ) :
    countWords L n ≤ Fintype.card α ^ n := by
  unfold countWords
  calc
    _ ≤ (univ : Finset (List.Vector α n)).card := card_filter_le _ _
    _ = _ := by rw [card_univ, Fintype.card_congr (Equiv.vectorEquivFin α n),
      Fintype.card_fun, Fintype.card_fin]

lemma proportion_nonneg [Fintype α] (L : Language α) (n : ℕ) :
    0 ≤ proportion L n := by unfold proportion; positivity

lemma proportion_le_one [Fintype α] [Nonempty α] (L : Language α) (n : ℕ) :
    proportion L n ≤ 1 := by
  unfold proportion
  apply (div_le_one (by have := Fintype.card_pos (α := α); positivity)).2
  exact_mod_cast countWords_le L n

lemma cesaroAverage_nonneg {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (n : ℕ) :
    0 ≤ cesaroAverage p n := div_nonneg (sum_nonneg fun _ _ => hp _) (by positivity)

lemma cesaroAverage_le_one {p : ℕ → ℝ} (hp : ∀ i, p i ≤ 1) (n : ℕ) :
    cesaroAverage p n ≤ 1 := by
  cases n with
  | zero => simp [cesaroAverage]
  | succ n =>
    unfold cesaroAverage
    apply (div_le_one (by positivity)).2
    calc
      _ ≤ ∑ _ ∈ range (n+1), (1 : ℝ) := sum_le_sum fun _ _ => hp _
      _ = _ := by simp

noncomputable def abelMean (p : ℕ → ℝ) (r : ℝ) : ℝ :=
  (1-r) * ∑' n, p n * r ^ n

private noncomputable def kernel (r : ℝ) (n : ℕ) : ℝ :=
  (1-r)^2 * (n + 1 : ℝ) * r ^ n

private lemma kernel_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ kernel r n := by
  unfold kernel
  positivity

private lemma kernel_hasSum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (kernel r) 1 := by
  have hr'' : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hr'').add
    (hasSum_geometric_of_lt_one hr hr')).mul_left ((1-r)^2)
  convert h using 1
  · funext n
    unfold kernel
    ring
  · have hn : 1 - r ≠ 0 := by linarith
    field_simp [hn]
    ring

private lemma power_summable {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : Summable (fun n => p n * r^n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n).1 (pow_nonneg hr n)) _
    (summable_geometric_of_lt_one hr hr')
  exact fun n => mul_le_of_le_one_left (pow_nonneg hr n) (hp n).2

private lemma abelMean_eq_kernel {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    abelMean p r = ∑' n, kernel r n * cesaroAverage p (n+1) := by
  have hf : Summable (fun n => ‖p n * r^n‖) := by
    convert power_summable hp hr hr' using 1
    funext n
    exact Real.norm_of_nonneg (mul_nonneg (hp n).1 (pow_nonneg hr n))
  have hg : Summable (fun n : ℕ => ‖r^n‖) := by
    convert summable_geometric_of_lt_one hr hr' using 1
    funext n
    exact Real.norm_of_nonneg (pow_nonneg hr n)
  have h := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
  have factored (n : ℕ) :
      (∑ k ∈ range (n+1), (p k * r ^ k) * r ^ (n-k)) =
      (∑ k ∈ range (n+1), p k) * r ^ n := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by simpa using hk)]
  simp_rw [factored, tsum_geometric_of_lt_one hr hr'] at h
  have hkernel (n : ℕ) :
      kernel r n * cesaroAverage p (n+1) = (1-r)^2 * ((∑ k ∈ range (n+1), p k) * r^n) := by
    simp only [kernel, cesaroAverage, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simp_rw [hkernel]
  rw [tsum_mul_left, ← h, abelMean]
  have hn : 1 - r ≠ 0 := by linarith
  field_simp

private lemma kernel_mul_summable {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n => kernel r n * cesaroAverage p (n+1)) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (kernel_nonneg hr n) (cesaroAverage_nonneg (fun i => (hp i).1) _))
    (fun n => mul_le_of_le_one_right (kernel_nonneg hr n)
      (cesaroAverage_le_one (fun i => (hp i).2) _))
    (kernel_hasSum hr hr').summable

private lemma kernel_prefix_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (N : ℕ) :
    Tendsto (fun j => ∑ n ∈ range N, kernel (r j) n) atTop (𝓝 0) := by
  rw [← Finset.sum_const_zero (s := range N)]
  apply tendsto_finsetSum
  intro n _
  have h : Continuous (fun r => kernel r n) := by unfold kernel; fun_prop
  simpa [kernel, Function.comp_def] using (h.tendsto 1).comp hr

private lemma kernel_tail_bound {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ)
    (hN : ∀ n ≥ N, c ≤ cesaroAverage p (n+1)) :
    c * (1 - ∑ n ∈ range N, kernel r n) ≤ abelMean p r := by
  let k := kernel r
  let f := fun n => k n * cesaroAverage p (n+1)
  have sk : Summable k := (kernel_hasSum hr hr').summable
  have sf : Summable f := kernel_mul_summable hp hr hr'
  have st : (∑' n, k (n+N)) = 1 - ∑ n ∈ range N, k n := by
    rw [eq_sub_iff_add_eq, add_comm, sk.sum_add_tsum_nat_add N]
    exact (kernel_hasSum hr hr').tsum_eq
  rw [abelMean_eq_kernel hp hr hr']
  change c * (1 - ∑ n ∈ range N, k n) ≤ ∑' n, f n
  rw [← st, ← tsum_mul_left, ← sf.sum_add_tsum_nat_add N]
  apply le_trans _ (le_add_of_nonneg_left (sum_nonneg fun n _ =>
    mul_nonneg (kernel_nonneg hr n) (cesaroAverage_nonneg (fun i => (hp i).1) _)))
  apply Summable.tsum_le_tsum
  · intro n
    dsimp [f, k]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hN (n+N) (Nat.le_add_left N n)) (kernel_nonneg hr _)
  · exact ((summable_nat_add_iff N).2 sk).mul_left c
  · exact (summable_nat_add_iff N).2 sf

/-- A subsequence of Abel means tending to zero forces arbitrarily small Cesàro means. -/
theorem frequently_cesaroAverage_lt_of_tendsto_abelMean_zero {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j ∧ r j < 1)
    (hr₁ : Tendsto r atTop (𝓝 1))
    (hz : Tendsto (fun j => abelMean p (r j)) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n in atTop, cesaroAverage p n < c := by
  by_contra h
  rw [not_frequently] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hlow (j : ℕ) :
      c * (1 - ∑ n ∈ range N, kernel (r j) n) ≤ abelMean p (r j) :=
    kernel_tail_bound hp (hr j).1 (hr j).2 N
      (fun n hn => le_of_not_gt (hN (n+1) (by omega)))
  have ht := tendsto_const_nhds (x := c) |>.mul
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (kernel_prefix_tendsto_zero hr₁ N))
  have := le_of_tendsto_of_tendsto' ht hz hlow
  simp at this
  exact hc.not_ge this

theorem abelMean_complement {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    abelMean (fun n => 1-p n) r = 1 - abelMean p r := by
  unfold abelMean
  simp_rw [sub_mul, one_mul]
  rw [(summable_geometric_of_lt_one hr hr').tsum_sub (power_summable hp hr hr'),
    tsum_geometric_of_lt_one hr hr']
  have hn : 1 - r ≠ 0 := by linarith
  field_simp

theorem frequently_lt_cesaroAverage_of_tendsto_abelMean_one {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j ∧ r j < 1)
    (hr₁ : Tendsto r atTop (𝓝 1))
    (ho : Tendsto (fun j => abelMean p (r j)) atTop (𝓝 1)) {c : ℝ} (hc : c < 1) :
    ∃ᶠ n in atTop, c < cesaroAverage p n := by
  have hcompl : Tendsto (fun j => abelMean (fun n => 1 - p n) (r j)) atTop (𝓝 0) := by
    simpa [show (fun j => abelMean (fun n => 1 - p n) (r j)) =
      fun j => 1 - abelMean p (r j) from funext fun j => abelMean_complement hp (hr j).1 (hr j).2]
      using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ho
  have hf := frequently_cesaroAverage_lt_of_tendsto_abelMean_zero
    (fun n => ⟨by linarith [(hp n).2], by linarith [(hp n).1]⟩) hr hr₁ hcompl (sub_pos.mpr hc)
  refine (hf.and_eventually (eventually_gt_atTop (0 : ℕ))).mono ?_
  rintro n ⟨h, hn⟩
  have heq : cesaroAverage (fun n => 1 - p n) n = 1 - cesaroAverage p n := by
    simp [cesaroAverage, Finset.sum_sub_distrib]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  rw [heq] at h
  linarith

end CesaroCFL
