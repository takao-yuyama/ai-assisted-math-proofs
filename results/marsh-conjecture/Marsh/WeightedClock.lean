import Mathlib

/-!
# Weighted endpoint clocks on a sampled time window

Coordinates are indexed from left to right. A real coefficient records both
the orientation of an endpoint and its multiplicity. The samples for different
target coordinates may be completely different.
-/

namespace Marsh.WeightedClock

open Finset
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Total variation at the samples numbered from zero to `N`, inclusive. -/
def variation (N : ℕ) (v : ℕ → E) : ℝ :=
  ∑ t ∈ range N, ‖v (t + 1) - v t‖

/-- A monotone or antitone sampled real clock travels its endpoint displacement. -/
theorem variation_clock (N : ℕ) (x : ℕ → ℝ) (hx : Monotone x ∨ Antitone x) :
    variation N x = |x N - x 0| := by
  rcases hx with hx | hx
  · simp only [variation, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx (Nat.zero_le N)))]
    convert sum_range_sub x N using 1
    exact sum_congr rfl fun t _ => abs_of_nonneg (sub_nonneg.mpr (hx (Nat.le_succ t)))
  · simp only [variation, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hx (Nat.zero_le N)))]
    calc
      _ = ∑ t ∈ range N, (x t - x (t + 1)) := by
        apply sum_congr rfl
        intro t _
        rw [abs_of_nonpos (sub_nonpos.mpr (hx (Nat.le_succ t)))]
        abel
      _ = _ := by rw [sum_range_sub']; abel

private theorem split_range_sum {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) {i p : ℕ} (hi : i < p) :
    ∑ j ∈ range p, f j =
      (∑ j ∈ range i, f j) + f i + ∑ j ∈ Ico (i + 1) p, f j := by
  rw [← sum_range_succ, sum_range_add_sum_Ico f hi]

/-- One increment of a neutral sum. No assumption on the signs or magnitudes
of the coefficients is required. -/
private theorem neutral_increment {p i : ℕ} (hi : i < p)
    (w : ℕ → ℝ) (B W : ℕ → E)
    (hz : ∑ j ∈ range p, w j • (B j + W j) = 0) :
    |w i| * ‖W i‖ ≤
      (∑ j ∈ range p, |w j| * ‖B j‖) +
      (∑ j ∈ range i, |w j| * ‖W j‖) +
      ∑ j ∈ Ico (i + 1) p, |w j| * ‖W j‖ := by
  simp only [smul_add, sum_add_distrib] at hz
  rw [split_range_sum (fun j => w j • W j) hi] at hz
  have heq : w i • W i = - ((∑ j ∈ range p, w j • B j) +
      (∑ j ∈ range i, w j • W j) + ∑ j ∈ Ico (i + 1) p, w j • W j) := by
    apply eq_neg_iff_add_eq_zero.mpr
    convert hz using 1
    abel
  rw [← Real.norm_eq_abs, ← norm_smul, heq, norm_neg]
  calc
    _ ≤ (‖∑ j ∈ range p, w j • B j‖ + ‖∑ j ∈ range i, w j • W j‖) +
        ‖∑ j ∈ Ico (i + 1) p, w j • W j‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ _ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        (add_le_add (add_le_add (norm_sum_le (range p) (fun j => w j • B j))
          (norm_sum_le (range i) (fun j => w j • W j)))
          (norm_sum_le (Ico (i + 1) p) (fun j => w j • W j)))

/-- Isolate the target's sampled wave variation in a signed neutral vector
sum. All background terms and all waves except that of the target remain. -/
theorem sampled_neutral_bound {p i : ℕ} (hi : i < p) (N : ℕ)
    (w : ℕ → ℝ) (B W : ℕ → ℕ → E)
    (neutral : ∀ t ≤ N, ∑ j ∈ range p, w j • (B j t + W j t) = 0) :
    |w i| * variation N (W i) ≤
      (∑ j ∈ range p, |w j| * variation N (B j)) +
      (∑ j ∈ range i, |w j| * variation N (W j)) +
      ∑ j ∈ Ico (i + 1) p, |w j| * variation N (W j) := by
  have step (t : ℕ) (ht : t ∈ range N) := by
    have ht' := mem_range.mp ht
    let dB j := B j (t+1) - B j t
    let dW j := W j (t+1) - W j t
    have h (j : ℕ) : w j • (dB j + dW j) =
        w j • (B j (t+1) + W j (t+1)) - w j • (B j t + W j t) := by
      rw [← smul_sub]
      congr 1
      dsimp [dB, dW]
      abel
    have hz : ∑ j ∈ range p, w j • (dB j + dW j) = 0 := by
      simp only [h, sum_sub_distrib, neutral _ (Nat.succ_le_of_lt ht'),
        neutral _ ht'.le, sub_self]
    exact neutral_increment hi w dB dW hz
  have swap (s : Finset ℕ) (v : ℕ → ℕ → E) :
      (∑ j ∈ s, |w j| * variation N (v j)) =
        ∑ t ∈ range N, ∑ j ∈ s, |w j| * ‖v j (t + 1) - v j t‖ := by
    simp only [variation, mul_sum]
    exact sum_comm
  rw [swap, swap, swap, ← sum_add_distrib, ← sum_add_distrib, variation, mul_sum]
  exact sum_le_sum step

omit [NormedSpace ℝ E] in
/-- A pointwise bound by a constant times the clock increments sums to the
same constant times the total clock displacement. -/
theorem variation_le_clock (N : ℕ) (v : ℕ → E) (x : ℕ → ℝ) (K : ℝ)
    (hx : Monotone x ∨ Antitone x)
    (h : ∀ t < N, ‖v (t+1) - v t‖ ≤ K * |x (t+1) - x t|) :
    variation N v ≤ K * |x N - x 0| := by
  rw [← variation_clock N x hx]
  simp only [variation, Real.norm_eq_abs, mul_sum]
  exact sum_le_sum fun t ht => h t (mem_range.mp ht)

omit [NormedSpace ℝ E] in
theorem clock_le_variation (N : ℕ) (v : ℕ → E) (x : ℕ → ℝ) (L : ℝ)
    (hx : Monotone x ∨ Antitone x)
    (h : ∀ t < N, L * |x (t+1) - x t| ≤ ‖v (t+1) - v t‖) :
    L * |x N - x 0| ≤ variation N v := by
  rw [← variation_clock N x hx]
  simp only [variation, Real.norm_eq_abs, mul_sum]
  exact sum_le_sum fun t ht => h t (mem_range.mp ht)

omit [NormedSpace ℝ E] in
/-- A bounded wave on `N+1` samples has variation at most twice its
amplitude times the number of consecutive pairs. -/
theorem variation_le_amplitude (N : ℕ) (v : ℕ → E) (A : ℝ)
    (h : ∀ t ≤ N, ‖v t‖ ≤ A) : variation N v ≤ (2 * N) * A := by
  calc
    _ ≤ ∑ _t ∈ range N, (A + A) := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      exact (norm_sub_le ..).trans (add_le_add (h _ ht') (h _ ht'.le))
    _ = _ := by simp; ring

private theorem sum_weight_le (s : Finset ℕ) (w f d : ℕ → ℝ) (K : ℝ)
    (h : ∀ j ∈ s, f j ≤ K * d j) :
    (∑ j ∈ s, |w j| * f j) ≤ K * ∑ j ∈ s, |w j| * d j := by
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  calc
    _ ≤ |w j| * (K * d j) := mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)
    _ = _ := by ring

/-- The full finite estimate. Each coordinate uses its signed multiplicity
`w j`. An exact tooth partition for the target is expressed by `target`.
Earlier waves are charged by travel and later waves by sampled amplitude. -/
theorem weighted_tooth_bound {p i : ℕ} (hi : i < p) (N : ℕ)
    (w : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (B W : ℕ → ℕ → E) (b K L : ℝ) (A : ℕ → ℝ)
    (clock : ∀ j < p, Monotone (x j) ∨ Antitone (x j))
    (neutral : ∀ t ≤ N, ∑ j ∈ range p, w j • (B j t + W j t) = 0)
    (background : ∀ j < p, ∀ t < N,
      ‖B j (t+1) - B j t‖ ≤ b * |x j (t+1) - x j t|)
    (earlier : ∀ j < i, ∀ t < N,
      ‖W j (t+1) - W j t‖ ≤ K * |x j (t+1) - x j t|)
    (later : ∀ j ∈ Ico (i+1) p, ∀ t ≤ N, ‖W j t‖ ≤ A j)
    (target : ∀ t < N, L * |x i (t+1) - x i t| ≤ ‖W i (t+1) - W i t‖) :
    L * (|w i| * |x i N - x i 0|) ≤
      b * (∑ j ∈ range p, |w j| * |x j N - x j 0|) +
      K * (∑ j ∈ range i, |w j| * |x j N - x j 0|) +
      (2 * N) * ∑ j ∈ Ico (i+1) p, |w j| * A j := by
  let travel j := |x j N - x j 0|
  calc
    _ = |w i| * (L * travel i) := by dsimp [travel]; ring
    _ ≤ |w i| * variation N (W i) := mul_le_mul_of_nonneg_left
      (clock_le_variation _ _ _ _ (clock _ hi) target) (abs_nonneg _)
    _ ≤ _ := sampled_neutral_bound hi N w B W neutral
    _ ≤ _ := by
      apply add_le_add (add_le_add ?_ ?_) ?_
      · exact sum_weight_le _ _ _ travel _ fun j hj =>
          variation_le_clock _ _ _ _ (clock j (mem_range.mp hj)) (background j (mem_range.mp hj))
      · exact sum_weight_le _ _ _ travel _ fun j hj =>
          variation_le_clock _ _ _ _ (clock j ((mem_range.mp hj).trans hi))
            (earlier j (mem_range.mp hj))
      · exact sum_weight_le _ _ _ A _ fun j hj =>
          variation_le_amplitude _ _ _ (later j hj)

/-- Nonnegative amplitudes on unit radial directions retain at least their
scalar difference when measured as a vector increment. Applies also to the
first and last partial tooth arms. -/
theorem radial_increment_lower {h k : ℝ} {u v : E}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |h - k| ≤ ‖h • u - k • v‖ := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, abs_of_nonneg hk,
    hu, hv, mul_one] using abs_norm_sub_norm_le (h • u) (k • v)

/-- The upper variation coefficient for a radial wave is the height
Lipschitz constant plus the maximal height times the direction constant. -/
theorem radial_increment_upper {h k A L C d : ℝ} {u v : E}
    (hk : 0 ≤ k) (hkA : k ≤ A) (hu : ‖u‖ = 1)
    (hdh : |h-k| ≤ L*d) (hdu : ‖u-v‖ ≤ C*d) :
    ‖h • u - k • v‖ ≤ (L + A*C)*d := by
  have heq : h • u - k • v = (h-k) • u + k • (u-v) := by
    rw [sub_smul, smul_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖(h-k) • u‖ + ‖k • (u-v)‖ := norm_add_le _ _
    _ = |h-k| + k*‖u-v‖ := by simp [norm_smul, hu, abs_of_nonneg hk]
    _ ≤ L*d + A*(C*d) := add_le_add hdh
      (mul_le_mul hkA hdu (norm_nonneg _) (hk.trans hkA))
    _ = _ := by ring

/-- Geometric loss after `p` left-to-right endpoint estimates with coefficient
`c` on the earlier travel. -/
def gain (c : ℝ) (p : ℕ) := ∑ j ∈ range p, (1+c)^j

theorem gain_nonneg {c : ℝ} (hc : 0 ≤ 1+c) (p : ℕ) : 0 ≤ gain c p :=
  sum_nonneg fun _ _ => pow_nonneg hc _

theorem gain_succ (c : ℝ) (p : ℕ) : gain c (p+1) = (1+c)*gain c p + 1 := by
  simp only [gain, sum_range_succ', pow_succ', pow_zero, ← mul_sum]

theorem gain_closed (c : ℝ) (p : ℕ) : c * gain c p = (1+c)^p - 1 := by
  simpa [gain] using mul_geom_sum (1+c) p

theorem gain_one (p : ℕ) : gain 1 p = 2^p-1 := by
  have h := gain_closed 1 p
  norm_num at h
  exact h

theorem gain_two (p : ℕ) : gain 2 p = (3^p-1)/2 := by
  have h := gain_closed 2 p
  norm_num at h
  linarith

/-- Sharp prefix inequality; no upper bound on the entries (which may
already contain arbitrarily large multiplicities) is used. -/
theorem prefix_bound (x : ℕ → ℝ) (p : ℕ) (c A : ℝ) (hc : 0 ≤ 1+c)
    (row : ∀ i < p, x i ≤ A + c * ∑ j ∈ range i, x j) :
    (∑ j ∈ range p, x j) ≤ gain c p * A := by
  have boundUpTo (k : ℕ) (hk : k ≤ p) :
      (∑ j ∈ range k, x j) ≤ gain c k * A := by
    induction k with
    | zero => simp [gain]
    | succ k ih =>
      have hk' : k < p := hk
      rw [sum_range_succ, gain_succ]
      calc
        _ ≤ (∑ j ∈ range k, x j) + (A + c * ∑ j ∈ range k, x j) :=
          add_le_add le_rfl (row k hk')
        _ = (1+c) * (∑ j ∈ range k, x j) + A := by ring
        _ ≤ (1+c) * (gain c k * A) + A :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hk'.le) hc) le_rfl
        _ = _ := by ring
  exact boundUpTo p le_rfl

/-- Quantitative upper bound on total weighted travel from the coordinate
rows. In applications `x j = |w j| * travel j`, and `ε` is a common upper
bound on the sampled tails and any omitted stationary-coordinate error. -/
theorem total_travel_bound (x : ℕ → ℝ) (p : ℕ) (L b c ε : ℝ)
    (hc : 0 ≤ 1+c) (gap : gain c p * b < L)
    (row : ∀ i < p, L*x i ≤ b * (∑ j ∈ range p, x j) +
      (c*L) * (∑ j ∈ range i, x j) + ε) :
    (∑ j ∈ range p, x j) ≤ (gain c p * ε) / (L - gain c p * b) := by
  let D := ∑ j ∈ range p, x j
  have scaled (i : ℕ) (hi : i < p) :
      L*x i ≤ (b*D+ε) + c * (∑ j ∈ range i, L*x j) := by
    rw [← mul_sum]
    calc
      _ ≤ _ := row i hi
      _ = _ := by dsimp [D]; ring
  have h := prefix_bound (fun j => L*x j) p c (b*D+ε) hc scaled
  rw [← mul_sum] at h
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  dsimp [D] at h
  linarith only [h]

/-- If every member of a sequence has a positive amount of weighted travel,
vanishing errors contradict any slope above the sharp prefix threshold.
Weights may be included in `x` separately at each `n`. -/
theorem no_positive_window (x : ℕ → ℕ → ℝ) (p : ℕ) (L b c δ : ℝ) (ε : ℕ → ℝ)
    (hc : 0 ≤ 1+c) (gap : gain c p * b < L) (hδ : 0 < δ)
    (positive : ∀ n, δ ≤ ∑ j ∈ range p, x n j)
    (vanishes : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (row : ∀ n i, i < p → L*x n i ≤ b * (∑ j ∈ range p, x n j) +
      (c*L) * (∑ j ∈ range i, x n j) + ε n) : False := by
  have lim : Filter.Tendsto (fun n => (gain c p * ε n) / (L - gain c p * b))
      Filter.atTop (𝓝 0) := by
    simpa using (vanishes.const_mul (gain c p)).div_const (L - gain c p * b)
  have hnonpos : δ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds lim fun n =>
    (positive n).trans (total_travel_bound _ _ _ _ _ _ hc gap (row n))
  exact hδ.not_ge hnonpos

end Marsh.WeightedClock

namespace Marsh.WeightedClock.Dyadic

open Finset
open scoped BigOperators

/-- Number of teeth in large block `j` of grid `n` on the unit circle. -/
def cells (n j : ℕ) : ℕ := 2^(n+j)

/-- Width of a full tooth (the amplitude for slope 1 is half this value). -/
noncomputable def width (n j : ℕ) : ℝ := ((n : ℝ) * cells n j)⁻¹

theorem cells_pos (n j : ℕ) : 0 < cells n j := by
  unfold cells
  positivity

theorem cells_succ (n j : ℕ) : cells n (j+1) = 2 * cells n j := by
  simp [cells, ← Nat.add_assoc, pow_succ']

theorem cells_mono (n : ℕ) : Monotone (cells n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [cells_succ]
  omega

/-- Summing all blocks up to `j` costs less than twice the final term. -/
theorem prefix_cells (n j : ℕ) :
    (∑ k ∈ range (j+1), cells n k) + cells n 0 = 2*cells n j := by
  induction j with
  | zero => simp; omega
  | succ j ih => rw [sum_range_succ, cells_succ]; omega

theorem width_nonneg (n j : ℕ) : 0 ≤ width n j := by
  unfold width
  positivity

theorem width_offset (n j k : ℕ) :
    width n (j+k) = width n j / (2:ℝ)^k := by
  simp only [width, cells, ← Nat.add_assoc, pow_add _ (n+j) k,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The cardinal multiplicity of all cells wider than any threshold obeys
the exact weak-L¹ bound `2 / n`. -/
theorem weak_width_count {n : ℕ} (hn : 0 < n) (s : ℝ) :
    s * ((∑ j ∈ (range n).filter (fun j => s ≤ width n j), cells n j : ℕ) : ℝ) ≤ 2 / n := by
  classical
  let S := (range n).filter (fun j => s ≤ width n j)
  change s * ((∑ j ∈ S, cells n j : ℕ) : ℝ) ≤ 2 / n
  by_cases hs : S.Nonempty
  · let j := S.max' hs
    have hj := S.max'_mem hs
    have hsj : s ≤ width n j := (mem_filter.mp hj).2
    have sub : S ⊆ range (j+1) := fun k hk =>
      mem_range.mpr (Nat.lt_succ_of_le (S.le_max' k hk))
    have hc : (∑ k ∈ S, cells n k) ≤ 2*cells n j := by
      have hs' := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => Nat.zero_le (cells n k))
      have := prefix_cells n j
      omega
    have hc' : ((∑ k ∈ S, cells n k : ℕ) : ℝ) ≤ 2*(cells n j : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ width n j * (2*(cells n j : ℝ)) :=
        mul_le_mul hsj hc' (by positivity) (width_nonneg _ _)
      _ = _ := by
        have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hjc : (cells n j : ℝ) ≠ 0 := by exact_mod_cast (cells_pos n j).ne'
        unfold width
        field_simp
  · simp only [not_nonempty_iff_eq_empty.mp hs, sum_empty, Nat.cast_zero, mul_zero]
    positivity

/-- A spatial interval ending in block `j` contains at most the full
half-tooth count of blocks `0,...,j` plus two end corrections. This count
times a right-hand width in block `j+k` tends to zero even when `k=0`. -/
theorem samples_mul_right_width {n j N : ℕ} (hn : 0 < n) (k : ℕ)
    (count : N ≤ (∑ a ∈ range (j+1), 2*cells n a) + 2) :
    (N : ℝ) * width n (j+k) ≤ (6 / (n : ℝ)) / (2:ℝ)^k := by
  have hcount : N ≤ 6*cells n j := by
    rw [← mul_sum] at count
    have := prefix_cells n j
    have := cells_pos n j
    omega
  have hc : (N : ℝ) ≤ 6*(cells n j : ℝ) := by exact_mod_cast hcount
  rw [width_offset, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (6*(cells n j : ℝ)) * width n j :=
      mul_le_mul_of_nonneg_right hc (width_nonneg _ _)
    _ = _ := by
      have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hjc : (cells n j : ℝ) ≠ 0 := by exact_mod_cast (cells_pos n j).ne'
      unfold width
      field_simp

end Marsh.WeightedClock.Dyadic

namespace Marsh.WeightedClock.Partition

open Finset Set

/-- A finite set of indicated times inside a closed window can be visited
in order with at most one more sampling interval than indicated times. -/
theorem sorted_time_net (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ t ∈ s, t ∈ Icc a b) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), N ≤ s.card+1 ∧ Monotone τ ∧
      τ 0 = a ∧ τ N = b ∧ (∀ j, τ j ∈ Icc a b) ∧
      ∀ t ∈ s, ∃ j ≤ N, τ j = t := by
  classical
  let T := insert a (insert b s)
  have ha : a ∈ T := mem_insert_self ..
  have hb : b ∈ T := mem_insert_of_mem (mem_insert_self ..)
  have hT (v : ℝ) (hv : v ∈ T) : v ∈ Icc a b := by
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨le_rfl, hab⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨hab, le_rfl⟩
    exact hs _ hv
  have hn : T.Nonempty := ⟨a, ha⟩
  let N := T.card - 1
  have size : T.card = N+1 := by
    have := card_pos.mpr hn
    dsimp [N]
    omega
  let ord := T.orderEmbOfFin size
  let idx (k : ℕ) : Fin (N+1) := ⟨min k N, Nat.lt_succ_of_le (min_le_right ..)⟩
  let τ := fun k => ord (idx k)
  have mono : Monotone τ := fun j k hjk => ord.monotone (min_le_min_right N hjk)
  have bounded (k : ℕ) : τ k ∈ Icc a b := hT _ (T.orderEmbOfFin_mem size (idx k))
  have covers (t : ℝ) (ht : t ∈ T) : ∃ j ≤ N, τ j = t := by
    obtain ⟨j, hj⟩ : t ∈ Set.range ord := by rwa [range_orderEmbOfFin]
    refine ⟨j.val, by omega, ?_⟩
    have hi : idx j.val = j := Fin.ext (min_eq_left (by omega))
    simpa [τ, hi] using hj
  obtain ⟨j, _, hj⟩ := covers a ha
  obtain ⟨k, hk, hk'⟩ := covers b hb
  have bound : N ≤ s.card+1 := by
    have h1 := card_insert_le a (insert b s)
    have h2 := card_insert_le b s
    change (insert a (insert b s)).card = N+1 at size
    omega
  refine ⟨N, τ, bound, mono,
    le_antisymm ((mono (Nat.zero_le j)).trans_eq hj) (bounded 0).1,
    le_antisymm (bounded N).2 (hk' ▸ mono hk), bounded, ?_⟩
  exact fun t ht => covers t (mem_insert_of_mem (mem_insert_of_mem ht))

/-- For a continuous clock on a closed window, sample one hitting time of
each critical value it traverses, with the two window endpoints included.
Monotonicity is only needed below to separate consecutive samples. -/
theorem sample_critical_values (cuts : Finset ℝ) (x : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn x (Icc a b)) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), N ≤ cuts.card+1 ∧ Monotone τ ∧
      τ 0 = a ∧ τ N = b ∧ (∀ j, τ j ∈ Icc a b) ∧
      ∀ z ∈ cuts, z ∈ uIcc (x a) (x b) → ∃ j ≤ N, x (τ j) = z := by
  classical
  let S := cuts.filter fun z => z ∈ uIcc (x a) (x b)
  have hit (z : ℝ) (hz : z ∈ S) : ∃ t ∈ Icc a b, x t = z := by
    have hz' := (mem_filter.mp hz).2
    rcases le_total (x a) (x b) with h | h
    · rw [uIcc_of_le h] at hz'
      exact intermediate_value_Icc hab hc hz'
    · rw [uIcc_of_ge h] at hz'
      exact intermediate_value_Icc' hab hc hz'
  let chooseTime (z : ℝ) := if h : z ∈ S then (hit z h).choose else a
  have choose_spec (z : ℝ) (hz : z ∈ S) :
      chooseTime z ∈ Icc a b ∧ x (chooseTime z) = z := by
    simpa [chooseTime, hz] using (hit z hz).choose_spec
  let times := S.image chooseTime
  have bounded : ∀ t ∈ times, t ∈ Icc a b := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    exact (choose_spec z hz).1
  obtain ⟨N, τ, hN, hm, h₀, h₁, hb, cover⟩ := sorted_time_net times hab bounded
  have hsize : times.card ≤ cuts.card :=
    card_image_le.trans (card_le_card (filter_subset ..))
  refine ⟨N, τ, by omega, hm, h₀, h₁, hb, ?_⟩
  intro z hz hz'
  have hzS : z ∈ S := mem_filter.mpr ⟨hz, hz'⟩
  obtain ⟨j, hj, eq⟩ := cover _ (mem_image_of_mem chooseTime hzS)
  exact ⟨j, hj, eq ▸ (choose_spec z hzS).2⟩

/-- Once all critical values between the endpoints are sampled, none is
strictly between consecutive values of a monotone or antitone clock. -/
theorem no_cut_between (cuts : Finset ℝ) (v : ℕ → ℝ) (N : ℕ)
    (mono : Monotone v ∨ Antitone v)
    (cover : ∀ z ∈ cuts, z ∈ uIcc (v 0) (v N) → ∃ j ≤ N, v j = z) :
    ∀ t < N, ∀ z ∈ cuts, z ∉ uIoo (v t) (v (t+1)) := by
  intro t ht z hz hz'
  rcases mono with h | h
  · rw [uIoo_of_le (h (Nat.le_succ _))] at hz'
    have h₀ := h (Nat.zero_le t)
    have h₁ := h (show t+1 ≤ N from ht)
    obtain ⟨j, _, rfl⟩ := cover z hz
      (by rw [uIcc_of_le (h (Nat.zero_le N))]; exact ⟨h₀.trans hz'.1.le, hz'.2.le.trans h₁⟩)
    rcases le_or_gt j t with hj | hj
    · exact hz'.1.not_ge (h hj)
    · exact hz'.2.not_ge (h hj)
  · rw [uIoo_of_ge (h (Nat.le_succ _))] at hz'
    have h₀ := h (Nat.zero_le t)
    have h₁ := h (show t+1 ≤ N from ht)
    obtain ⟨j, _, rfl⟩ := cover z hz
      (by rw [uIcc_of_ge (h (Nat.zero_le N))]; exact ⟨h₁.trans hz'.1.le, hz'.2.le.trans h₀⟩)
    rcases le_or_gt j t with hj | hj
    · exact hz'.2.not_ge (h hj)
    · exact hz'.1.not_ge (h hj)

end Marsh.WeightedClock.Partition

namespace Marsh.WeightedClock.Teeth

open Finset

/-- The next zero strictly to the right of `a`, with a repeated right endpoint
when `a` is the last zero. -/
noncomputable def nextZero (Z : Finset ℝ) (a : ℝ) : ℝ :=
  if h : (Z.filter (a < ·)).Nonempty then (Z.filter (a < ·)).min' h else a

/-- A sufficient cut set for the distance-to-zeros wave. -/
noncomputable def cuts (Z : Finset ℝ) : Finset ℝ :=
  Z ∪ Z.image (fun a => (a + nextZero Z a)/2)

theorem card_cuts_le (Z : Finset ℝ) : (cuts Z).card ≤ 2*Z.card := by
  unfold cuts
  have h := card_union_le Z (Z.image (fun a => (a + nextZero Z a)/2))
  have h' := card_image_le (s := Z) (f := fun a => (a + nextZero Z a)/2)
  omega

theorem nextZero_of_gap (Z : Finset ℝ) {a b : ℝ} (hb : b ∈ Z) (hab : a < b)
    (gap : ∀ z ∈ Z, z ≤ a ∨ b ≤ z) : nextZero Z a = b := by
  have hmem : b ∈ Z.filter (a < ·) := mem_filter.mpr ⟨hb, hab⟩
  have hn : (Z.filter (a < ·)).Nonempty := ⟨b, hmem⟩
  rw [nextZero, dite_eq_left hn]
  refine le_antisymm (min'_le _ _ hmem) ?_
  have hm := mem_filter.mp (min'_mem _ hn)
  exact (gap _ hm.1).resolve_left hm.2.not_ge

/-- On a gap of the zero set the height is the smaller distance to its two
ends, including at the midpoint or either zero. -/
theorem infDist_on_gap (Z : Finset ℝ) {a b x : ℝ} (ha : a ∈ Z) (hb : b ∈ Z)
    (hx : a ≤ x ∧ x ≤ b) (gap : ∀ z ∈ Z, z ≤ a ∨ b ≤ z) :
    Metric.infDist x (Z : Set ℝ) = min (x-a) (b-x) := by
  apply le_antisymm
  · apply le_min
    · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] using
        (Metric.infDist_le_dist_of_mem (x := x) (show a ∈ (Z : Set ℝ) from ha))
    · simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] using
        (Metric.infDist_le_dist_of_mem (x := x) (show b ∈ (Z : Set ℝ) from hb))
  · apply (Metric.le_infDist (show (Z : Set ℝ).Nonempty from ⟨a, ha⟩)).mpr
    intro z hz
    rw [Real.dist_eq]
    rcases gap z hz with hz | hz
    · rw [abs_of_nonneg (sub_nonneg.mpr (hz.trans hx.1))]
      exact (min_le_left ..).trans (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hz))]
      exact (min_le_right ..).trans (by linarith)

/-- A pair of increasing samples crossing no zero or genuine peak lies
entirely on one affine tooth arm. -/
theorem height_difference_of_no_cut (Z : Finset ℝ) {x y : ℝ} (hxy : x ≤ y)
    (left : ∃ z ∈ Z, z ≤ x) (right : ∃ z ∈ Z, y ≤ z)
    (noCut : ∀ z ∈ cuts Z, z ∉ Set.Ioo x y) :
    |Metric.infDist x (Z : Set ℝ) - Metric.infDist y (Z : Set ℝ)| = |x-y| := by
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · simp
  let S := Z.filter (· ≤ x)
  let T := Z.filter (y ≤ ·)
  obtain ⟨z₀, hz₀, h₀⟩ := left
  obtain ⟨z₁, hz₁, h₁⟩ := right
  have hs : S.Nonempty := ⟨z₀, mem_filter.mpr ⟨hz₀, h₀⟩⟩
  have ht : T.Nonempty := ⟨z₁, mem_filter.mpr ⟨hz₁, h₁⟩⟩
  let a := S.max' hs
  let b := T.min' ht
  have ha : a ∈ Z ∧ a ≤ x := mem_filter.mp (S.max'_mem hs)
  have hb : b ∈ Z ∧ y ≤ b := mem_filter.mp (T.min'_mem ht)
  have hab : a < b := lt_of_le_of_lt ha.2 (lt_of_lt_of_le hxy hb.2)
  have gap (z : ℝ) (hz : z ∈ Z) : z ≤ a ∨ b ≤ z := by
    by_cases hzx : z ≤ x
    · exact Or.inl (S.le_max' z (mem_filter.mpr ⟨hz, hzx⟩))
    have hyz : y ≤ z := le_of_not_gt fun hzy =>
      noCut z (mem_union_left _ hz) ⟨lt_of_not_ge hzx, hzy⟩
    exact Or.inr (T.min'_le z (mem_filter.mpr ⟨hz, hyz⟩))
  have hm : (a+b)/2 ∈ cuts Z := by
    apply mem_union_right
    exact mem_image.mpr ⟨a, ha.1, by rw [nextZero_of_gap Z hb.1 hab gap]⟩
  have hx := infDist_on_gap Z ha.1 hb.1 ⟨ha.2, hxy.le.trans hb.2⟩ gap
  have hy := infDist_on_gap Z ha.1 hb.1 ⟨ha.2.trans hxy.le, hb.2⟩ gap
  rw [hx, hy]
  by_cases hmx : (a+b)/2 ≤ x
  · rw [min_eq_right (by linarith : b-x ≤ x-a), min_eq_right (by linarith : b-y ≤ y-a)]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have hym : y ≤ (a+b)/2 := le_of_not_gt fun hmy =>
      noCut _ hm ⟨lt_of_not_ge hmx, hmy⟩
    rw [min_eq_left (by linarith : x-a ≤ b-x), min_eq_left (by linarith : y-a ≤ b-y)]
    congr 1
    ring

end Marsh.WeightedClock.Teeth

namespace Marsh.WeightedClock.Dyadic

open Finset

noncomputable def blockStart (n j : ℕ) : ℝ := (j:ℝ)/n

noncomputable def knot (n j r : ℕ) : ℝ := blockStart n j + (r:ℝ)*width n j

/-- All zeros in the first `K` large blocks, including the final right end. -/
noncomputable def zerosUpTo (n K : ℕ) : Finset ℝ :=
  insert (blockStart n K)
    ((range K).biUnion (fun j => (range (cells n j)).image (knot n j)))

noncomputable def height (n : ℕ) (x : ℝ) : ℝ := Metric.infDist x (zerosUpTo n n : Set ℝ)

theorem blockStart_mono (n : ℕ) : Monotone (blockStart n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)

@[simp] theorem blockStart_zero (n : ℕ) : blockStart n 0 = 0 := by simp [blockStart]

@[simp] theorem blockStart_self {n : ℕ} (hn : 0 < n) : blockStart n n = 1 := by
  simp [blockStart, hn.ne']

@[simp] theorem knot_zero (n j : ℕ) : knot n j 0 = blockStart n j := by simp [knot]

theorem knot_last {n : ℕ} (hn : 0 < n) (j : ℕ) : knot n j (cells n j) = blockStart n (j+1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (cells n j : ℝ) ≠ 0 := by exact_mod_cast (cells_pos n j).ne'
  unfold knot blockStart width
  push_cast
  field_simp

theorem knot_succ (n j r : ℕ) : knot n j (r+1) = knot n j r + width n j := by
  unfold knot
  push_cast
  ring

theorem knot_ge (n j r : ℕ) : blockStart n j ≤ knot n j r :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (width_nonneg ..))

theorem blockStart_mem {n K j : ℕ} (hj : j ≤ K) : blockStart n j ∈ zerosUpTo n K := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · apply mem_insert_of_mem
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj,
      mem_image.mpr ⟨0, mem_range.mpr (cells_pos ..), knot_zero ..⟩⟩
  · exact mem_insert_self ..

theorem knot_mem {n K j r : ℕ} (hn : 0 < n) (hj : j < K) (hr : r ≤ cells n j) :
    knot n j r ∈ zerosUpTo n K := by
  rcases lt_or_eq_of_le hr with hr | rfl
  · exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨j, mem_range.mpr hj, mem_image_of_mem _ (mem_range.mpr hr)⟩)
  · rw [knot_last hn]
    exact blockStart_mem hj

theorem card_zerosUpTo (n K : ℕ) :
    (zerosUpTo n K).card ≤ (∑ j ∈ range K, cells n j) + 1 := by
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  apply sum_le_sum
  exact fun j _ => card_image_le.trans (card_range _).le

/-- A right prefix can only add zeros at or beyond the old right endpoint. -/
theorem mem_prefix_or_right {n K M : ℕ} (hKM : K ≤ M) {z : ℝ} (hz : z ∈ zerosUpTo n M) :
    z ∈ zerosUpTo n K ∨ blockStart n K ≤ z := by
  rcases mem_insert.mp hz with rfl | hz
  · exact Or.inr (blockStart_mono n hKM)
  obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hz
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
  rcases lt_or_ge j K with h | h
  · exact Or.inl (mem_insert_of_mem (mem_biUnion.mpr ⟨j, mem_range.mpr h, mem_image_of_mem _ hr⟩))
  · exact Or.inr ((blockStart_mono _ h).trans (knot_ge ..))

theorem zerosUpTo_subset {n K M : ℕ} (hKM : K ≤ M) : zerosUpTo n K ⊆ zerosUpTo n M := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact blockStart_mem hKM
  obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hz
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨j, mem_range.mpr ((mem_range.mp hj).trans_le hKM), hz⟩)

/-- At a position in a prefix the full grid has the same height as the
truncated grid. This permits a local bound on the number of samples. -/
theorem height_eq_prefix {n K : ℕ} (hK : K ≤ n) {x : ℝ} (hx : x ≤ blockStart n K) :
    height n x = Metric.infDist x (zerosUpTo n K : Set ℝ) := by
  have he : blockStart n K ∈ zerosUpTo n K := blockStart_mem le_rfl
  apply le_antisymm
  · exact Metric.infDist_le_infDist_of_subset (zerosUpTo_subset hK) ⟨_, he⟩
  · apply (Metric.le_infDist (show (zerosUpTo n n : Set ℝ).Nonempty from
        ⟨_, blockStart_mem le_rfl⟩)).mpr
    intro z hz
    rcases mem_prefix_or_right hK hz with h | h
    · exact Metric.infDist_le_dist_of_mem h
    · apply (Metric.infDist_le_dist_of_mem (x := x) (show _ ∈ (zerosUpTo n K : Set ℝ) from he)).trans
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr (hx.trans h))]
      linarith

theorem adjacent_values (f : ℕ → ℝ) {x : ℝ} {M : ℕ} (hm : 0 < M)
    (h0 : f 0 ≤ x) (hM : x ≤ f M) :
    ∃ j < M, f j ≤ x ∧ x ≤ f (j+1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hx : x ≤ f M
    · by_cases hM₀ : M = 0
      · subst M; exact ⟨0, by omega, h0, hM⟩
      obtain ⟨j, hj, hj₁, hj₂⟩ := ih (by omega) hx
      exact ⟨j, by omega, hj₁, hj₂⟩
    · exact ⟨M, Nat.lt_succ_self M, le_of_not_ge hx, hM⟩

/-- Half the width bounds the height throughout one block, including its
right end. This uses both endpoints of the actual cell of the grid. -/
theorem height_le_halfwidth_on_block {n j : ℕ} (hn : 0 < n) (hj : j < n)
    {x : ℝ} (hx : blockStart n j ≤ x ∧ x ≤ blockStart n (j+1)) :
    height n x ≤ width n j / 2 := by
  obtain ⟨r, hr, h₀, h₁⟩ := adjacent_values (knot n j) (cells_pos n j)
    (by simpa using hx.1) (by simpa [knot_last hn] using hx.2)
  have hleft := Metric.infDist_le_dist_of_mem (x := x)
    (show knot n j r ∈ (zerosUpTo n n : Set ℝ) from knot_mem hn hj hr.le)
  have hright := Metric.infDist_le_dist_of_mem (x := x)
    (show knot n j (r+1) ∈ (zerosUpTo n n : Set ℝ) from knot_mem hn hj hr)
  change Metric.infDist x _ ≤ _
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₀)] at hleft
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁), knot_succ] at hright
  linarith

/-- The tail-height bound needs only a weak spatial order relative to the
left end of block `j`. -/
theorem height_le_halfwidth_right {n j : ℕ} (hn : 0 < n) (hj : j < n)
    {x : ℝ} (hx : blockStart n j ≤ x ∧ x ≤ 1) : height n x ≤ width n j / 2 := by
  obtain ⟨a, ha, ha₀, ha₁⟩ := adjacent_values (fun k => blockStart n (j+k)) (M := n-j)
    (by omega) (by simpa using hx.1) (by simpa [Nat.add_sub_of_le hj.le, blockStart_self hn] using hx.2)
  have order : j+a < n := by omega
  have hw : width n (j+a) ≤ width n j := by
    rw [width_offset]
    exact div_le_self (width_nonneg ..) (one_le_pow₀ (by norm_num))
  exact (height_le_halfwidth_on_block hn order ⟨ha₀, by simpa [Nat.add_assoc] using ha₁⟩).trans
    (by linarith)

theorem height_nonneg (n : ℕ) (x : ℝ) : 0 ≤ height n x := Metric.infDist_nonneg

theorem height_lipschitz (n : ℕ) (x y : ℝ) : |height n x - height n y| ≤ |x-y| := by
  simpa [height, Real.dist_eq] using (Metric.lipschitz_infDist_pt (zerosUpTo n n : Set ℝ)).dist_le_mul x y

/-- The sampling bound for this explicit mesh has no factor for the total
number of large blocks. It applies even to a target lying in a single block. -/
theorem sample_count_mul_width {n j N : ℕ} (hn : 0 < n)
    (count : N ≤ (Teeth.cuts (zerosUpTo n (j+1))).card + 1) :
    (N : ℝ) * width n j ≤ 4 / n := by
  have h₁ := Teeth.card_cuts_le (zerosUpTo n (j+1))
  have h₂ := card_zerosUpTo n (j+1)
  have h₃ := prefix_cells n j
  have h₄ : 2 ≤ cells n 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [cells, Nat.add_zero, pow_succ]
    have : 0 < 2^m := by positivity
    omega
  have h : N ≤ 4*cells n j := by omega
  have h' : (N : ℝ) ≤ 4*(cells n j : ℝ) := by exact_mod_cast h
  calc
    _ ≤ (4*(cells n j : ℝ)) * width n j := mul_le_mul_of_nonneg_right h' (width_nonneg ..)
    _ = _ := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hc : (cells n j : ℝ) ≠ 0 := by exact_mod_cast (cells_pos n j).ne'
      unfold width
      field_simp

theorem sampled_clock_mono {a b : ℝ} {x : ℝ → ℝ} {τ : ℕ → ℝ}
    (hx : MonotoneOn x (Set.Icc a b) ∨ AntitoneOn x (Set.Icc a b))
    (hτ : Monotone τ) (hb : ∀ k, τ k ∈ Set.Icc a b) :
    Monotone (fun k => x (τ k)) ∨ Antitone (fun k => x (τ k)) := by
  rcases hx with hx | hx
  · exact Or.inl fun j k hjk => hx (hb j) (hb k) (hτ hjk)
  · exact Or.inr fun j k hjk => hx (hb j) (hb k) (hτ hjk)

/-- A target clock moving on the actual `2^(n+j)` grid admits one ordered
partition for which every sampled height difference equals the clock travel.
The product of its interval count with the width at its rightmost block
is at most `4/n`. No auxiliary tooth-partition assumption is needed. -/
theorem exact_tooth_partition {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    (x : ℝ → ℝ) (cont : ContinuousOn x (Set.Icc a b))
    (mono : MonotoneOn x (Set.Icc a b) ∨ AntitoneOn x (Set.Icc a b))
    (unit : ∀ t ∈ Set.Icc a b, x t ∈ Set.Icc (0:ℝ) 1) :
    ∃ (j N : ℕ) (τ : ℕ → ℝ), j < n ∧ blockStart n j ≤ max (x a) (x b) ∧
      (N:ℝ)*width n j ≤ 4/n ∧ Monotone τ ∧ τ 0 = a ∧ τ N = b ∧
      (∀ k, τ k ∈ Set.Icc a b) ∧ ∀ k < N,
        |height n (x (τ (k+1))) - height n (x (τ k))| = |x (τ (k+1)) - x (τ k)| := by
  have hu := unit a ⟨le_rfl, hab⟩
  have hv := unit b ⟨hab, le_rfl⟩
  obtain ⟨j, hj, hj₀, hj₁⟩ := adjacent_values (blockStart n) hn
    (x := max (x a) (x b)) (by simpa using hu.1.trans (le_max_left (x a) (x b)))
    (by simpa [blockStart_self hn] using max_le hu.2 hv.2)
  let Z := zerosUpTo n (j+1)
  obtain ⟨N, τ, hN, hτ, h₀, h₁, hwin, cover⟩ :=
    Partition.sample_critical_values (Teeth.cuts Z) x hab cont
  let v k := x (τ k)
  have vm : Monotone v ∨ Antitone v := sampled_clock_mono mono hτ hwin
  have noCut := Partition.no_cut_between (Teeth.cuts Z) v N vm (by simpa [v, h₀, h₁] using cover)
  refine ⟨j, N, τ, hj, hj₀, sample_count_mul_width hn hN, hτ, h₀, h₁, hwin, ?_⟩
  intro k hk
  have rightEnd (s : ℕ) : v s ≤ blockStart n (j+1) := by
    rcases mono with m | m
    · exact (m (hwin s) ⟨hab, le_rfl⟩ (hwin s).2).trans ((le_max_right ..).trans hj₁)
    · exact (m ⟨le_rfl, hab⟩ (hwin s) (hwin s).1).trans ((le_max_left ..).trans hj₁)
  have left (s : ℕ) : ∃ z ∈ Z, z ≤ v s := ⟨blockStart n 0, blockStart_mem (Nat.zero_le _),
    by simpa using (unit _ (hwin s)).1⟩
  have right (s : ℕ) : ∃ z ∈ Z, v s ≤ z := ⟨_, blockStart_mem le_rfl, rightEnd s⟩
  change |height n (v (k+1)) - height n (v k)| = _
  rw [height_eq_prefix hj (rightEnd (k+1)), height_eq_prefix hj (rightEnd k)]
  rcases le_total (v (k+1)) (v k) with h | h
  · exact Teeth.height_difference_of_no_cut Z h (left _) (right _)
      (by simpa [Set.uIoo_of_ge h] using noCut k hk)
  · rw [abs_sub_comm, abs_sub_comm (x (τ (k+1))) (x (τ k))]
    exact Teeth.height_difference_of_no_cut Z h (left _) (right _)
      (by simpa [Set.uIoo_of_le h] using noCut k hk)

/-- A family of unit-interval endpoint clocks with their full swept ranges
weakly ordered. Equality is allowed between neighboring swept ranges. -/
structure OrderedClocks (p : ℕ) (a b : ℝ) where
  position : ℕ → ℝ → ℝ
  cont : ∀ j < p, ContinuousOn (position j) (Set.Icc a b)
  mono : ∀ j < p, MonotoneOn (position j) (Set.Icc a b) ∨ AntitoneOn (position j) (Set.Icc a b)
  bounded : ∀ j < p, ∀ t ∈ Set.Icc a b, position j t ∈ Set.Icc (0:ℝ) 1
  sweep_le : ∀ i j, i < j → j < p → ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, position i s ≤ position j t

noncomputable def travel {p : ℕ} {a b : ℝ} (X : OrderedClocks p a b) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  |w j| * |X.position j b - X.position j a|

theorem travel_le_weight {p : ℕ} {a b : ℝ} (hab : a ≤ b) (X : OrderedClocks p a b)
    (w : ℕ → ℝ) {j : ℕ} (hj : j < p) : travel X w j ≤ |w j| := by
  have ha := X.bounded j hj a ⟨le_rfl, hab⟩
  have hb := X.bounded j hj b ⟨hab, le_rfl⟩
  have h : |X.position j b - X.position j a| ≤ 1 := abs_le.mpr
    ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  simpa [travel] using mul_le_mul_of_nonneg_left h (abs_nonneg (w j))

theorem width_le_inv {n : ℕ} (hn : 0 < n) (j : ℕ) : width n j ≤ 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (1:ℝ) ≤ cells n j := by exact_mod_cast cells_pos n j
  have hd : (n:ℝ) ≤ n*(cells n j : ℝ) := by nlinarith
  simpa [width, one_div] using (inv_anti₀ hn' hd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def radialWave (n : ℕ) (L : ℝ) (e : ℝ → E) (s : ℝ) : E :=
  (L*height n s) • e s

/-- The coordinate row for the explicit dyadic radial perturbation. The
error is quantitative and uniform in the number of large blocks. It scales
linearly with the sum of absolute multiplicities. -/
theorem ordered_clock_row {n p i : ℕ} (hn : 0 < n) (hi : i < p) {a b : ℝ} (hab : a ≤ b)
    (X : OrderedClocks p a b) (w : ℕ → ℝ) (B e : ℝ → E) (bLip C L : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (unit : ∀ s, ‖e s‖ = 1)
    (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|)
    (neutral : ∀ t ∈ Set.Icc a b,
      ∑ j ∈ range p, w j • (B (X.position j t) + radialWave n L e (X.position j t)) = 0) :
    L*travel X w i ≤ bLip*(∑ j ∈ range p, travel X w j) +
      L*(∑ j ∈ range i, travel X w j) +
      (L*(4+C/2)/n)*(∑ j ∈ range p, |w j|) := by
  obtain ⟨J, N, τ, hJ, hleft, budget, hτ, h₀, h₁, win, tooth⟩ := exact_tooth_partition hn hab
    (X.position i) (X.cont i hi) (X.mono i hi) (X.bounded i hi)
  let x j t := X.position j (τ t)
  let H := L*(width n 0/2)
  let A := L*(width n J/2)
  have clock (j : ℕ) (hj : j < p) : Monotone (x j) ∨ Antitone (x j) :=
    sampled_clock_mono (X.mono j hj) hτ win
  have globalHeight (j : ℕ) (hj : j < p) (t : ℕ) : L*height n (x j t) ≤ H := by
    apply mul_le_mul_of_nonneg_left _ hL
    have hx := X.bounded j hj _ (win t)
    exact height_le_halfwidth_right hn hn ⟨by simpa [x] using hx.1, hx.2⟩
  have early (j : ℕ) (hj : j < i) (t : ℕ) (_ : t < N) :
      ‖radialWave n L e (x j (t+1)) - radialWave n L e (x j t)‖ ≤
        (L + H*C) * |x j (t+1) - x j t| := by
    apply radial_increment_upper (mul_nonneg hL (height_nonneg ..))
      (globalHeight j (hj.trans hi) t) (unit _) _ (dirLip ..)
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (height_lipschitz ..) hL
  have late (j : ℕ) (hj : j ∈ Ico (i+1) p) (t : ℕ) (_ : t ≤ N) :
      ‖radialWave n L e (x j t)‖ ≤ A := by
    have h := mem_Ico.mp hj
    have hr : max (X.position i a) (X.position i b) ≤ x j t :=
      max_le (X.sweep_le i j h.1 h.2 a ⟨le_rfl, hab⟩ _ (win t))
        (X.sweep_le i j h.1 h.2 b ⟨hab, le_rfl⟩ _ (win t))
    have hh := height_le_halfwidth_right hn hJ ⟨hleft.trans hr, (X.bounded j h.2 _ (win t)).2⟩
    simpa only [radialWave, norm_smul, Real.norm_eq_abs, unit, mul_one,
      abs_of_nonneg (mul_nonneg hL (height_nonneg n (x j t))), A] using
        mul_le_mul_of_nonneg_left hh hL
  have target (t : ℕ) (ht : t < N) :
      L*|x i (t+1)-x i t| ≤ ‖radialWave n L e (x i (t+1)) - radialWave n L e (x i t)‖ := by
    have h := radial_increment_lower
      (mul_nonneg hL (height_nonneg n (x i (t+1)))) (mul_nonneg hL (height_nonneg n (x i t)))
      (unit (x i (t+1))) (unit (x i t))
    rw [← mul_sub, abs_mul, abs_of_nonneg hL, show |height n (x i (t+1)) - height n (x i t)| =
      |x i (t+1)-x i t| from tooth t ht] at h
    exact h
  have raw := weighted_tooth_bound hi N w x (fun j t => B (x j t)) (fun j t => radialWave n L e (x j t))
    bLip (L+H*C) L (fun _ => A) clock (fun t _ => neutral _ (win t))
    (fun j _ t _ => baseLip ..) early late target
  have row : L*travel X w i ≤ bLip*(∑ j ∈ range p, travel X w j) +
      (L+H*C)*(∑ j ∈ range i, travel X w j) +
      (2*(N:ℝ))*(∑ j ∈ Ico (i+1) p, |w j| * A) := by
    simpa only [travel, x, h₀, h₁] using raw
  let M := ∑ j ∈ range p, |w j|
  let P := ∑ j ∈ range i, travel X w j
  have hM : 0 ≤ M := sum_nonneg fun j _ => abs_nonneg _
  have hP : P ≤ M := by
    apply (sum_le_sum (s := range i) (fun j hj => travel_le_weight hab X w ((mem_range.mp hj).trans hi))).trans
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi.le) (fun _ _ _ => abs_nonneg _)
  have hright : (∑ j ∈ Ico (i+1) p, |w j|) ≤ M :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) (fun _ _ _ => abs_nonneg _)
  have tail : (2*(N:ℝ))*(∑ j ∈ Ico (i+1) p, |w j| * A) ≤ ((4/(n:ℝ))*L)*M := by
    rw [← sum_mul]
    calc
      _ = ((N:ℝ)*width n J*L)*(∑ j ∈ Ico (i+1) p, |w j|) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right budget hL) hright
        (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have crest : H*C*P ≤ (L*((1/(n:ℝ))/2)*C)*M := by
    have hh : H ≤ L*((1/(n:ℝ))/2) := mul_le_mul_of_nonneg_left (by linarith [width_le_inv hn 0]) hL
    exact (mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg hL (div_nonneg (width_nonneg ..) (by norm_num))) hC)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hC) hM)
  calc
    _ ≤ _ := row
    _ = bLip*(∑ j ∈ range p, travel X w j) + L*P + H*C*P +
        (2*(N:ℝ))*(∑ j ∈ Ico (i+1) p, |w j| * A) := by dsimp [P]; ring
    _ ≤ bLip*(∑ j ∈ range p, travel X w j) + L*P + (L*((1/(n:ℝ))/2)*C)*M +
        ((4/(n:ℝ))*L)*M := add_le_add (add_le_add le_rfl crest) tail
    _ = _ := by dsimp [P, M]; ring

/-- Explicit finite-grid obstruction on a linearly ordered clock window. The
slope threshold depends on the number of coordinates and the background
Lipschitz constant. The mesh-error term records the absolute weight sum. -/
theorem ordered_window_bound {n p : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    (X : OrderedClocks p a b) (w : ℕ → ℝ) (B e : ℝ → E) (bLip C L : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (gap : (2^p-1)*bLip < L) (unit : ∀ s, ‖e s‖ = 1)
    (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|)
    (neutral : ∀ t ∈ Set.Icc a b,
      ∑ j ∈ range p, w j • (B (X.position j t) + radialWave n L e (X.position j t)) = 0) :
    (∑ j ∈ range p, travel X w j) ≤
      ((2^p-1)*((L*(4+C/2)/n)*(∑ j ∈ range p, |w j|))) / (L-(2^p-1)*bLip) := by
  rw [← gain_one]
  apply total_travel_bound (c := 1) (hc := by norm_num) (gap := by simpa [gain_one] using gap)
  intro i hi
  simpa using ordered_clock_row hn hi hab X w B e bLip C L hC hL unit baseLip dirLip neutral

/-- The windows, clocks, and weights may change with the mesh. Vanishing
total absolute weight divided by the mesh index suffices for contradiction.
In particular, any fixed multiplicities meet this condition along grids
tending to infinity. -/
theorem no_positive_ordered_windows {p : ℕ} (grid : ℕ → ℕ) (hn : ∀ k, 0 < grid k)
    (a b : ℕ → ℝ) (hab : ∀ k, a k ≤ b k) (X : ∀ k, OrderedClocks p (a k) (b k))
    (w : ℕ → ℕ → ℝ) (B e : ℝ → E) (bLip C L δ : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (gap : (2^p-1)*bLip < L) (hδ : 0 < δ)
    (unit : ∀ s, ‖e s‖ = 1) (baseLip : ∀ s t, ‖B s-B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s-e t‖ ≤ C*|s-t|)
    (neutral : ∀ k t, t ∈ Set.Icc (a k) (b k) →
      ∑ j ∈ range p, w k j • (B ((X k).position j t) +
        radialWave (grid k) L e ((X k).position j t)) = 0)
    (positive : ∀ k, δ ≤ ∑ j ∈ range p, travel (X k) (w k) j)
    (small : Filter.Tendsto (fun k => (∑ j ∈ range p, |w k j|) / (grid k : ℝ))
      Filter.atTop (nhds 0)) : False := by
  let K := ((2:ℝ)^p-1)*L*(4+C/2) / (L-(2^p-1)*bLip)
  have upper (k : ℕ) : δ ≤ K*((∑ j ∈ range p, |w k j|)/(grid k:ℝ)) := by
    apply (positive k).trans
    apply (ordered_window_bound (hn k) (hab k) (X k) (w k) B e bLip C L hC hL gap unit
      baseLip dirLip (neutral k)).trans_eq
    dsimp [K]
    ring
  have lim : Filter.Tendsto (fun k => K*((∑ j ∈ range p, |w k j|)/(grid k:ℝ)))
      Filter.atTop (nhds 0) := by simpa using small.const_mul K
  exact hδ.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds lim upper)

#print axioms exact_tooth_partition
#print axioms ordered_window_bound
#print axioms no_positive_ordered_windows

end Marsh.WeightedClock.Dyadic
