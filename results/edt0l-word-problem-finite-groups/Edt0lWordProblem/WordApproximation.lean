import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Binary words approximating a cumulative volume

At each boundary of the equally spaced grid, round down the desired cumulative count.
Monotonicity and a Lipschitz bound ensure that consecutive rounded counts differ by at most one.
-/

namespace Edt0lWordProblem

open scoped BigOperators

/-- The rounded cumulative count at grid boundary i. -/
noncomputable def sampledPrefix (F : ℝ → ℝ) (N i : ℕ) : ℤ :=
  ⌊(N : ℝ) * F ((i : ℝ) / N)⌋

/-- A cell receives true when its right boundary increases the rounded count. -/
noncomputable def sampledColor (F : ℝ → ℝ) (N i : ℕ) : Bool :=
  decide (sampledPrefix F N i < sampledPrefix F N (i + 1))

/-- The binary word obtained by rounding the cumulative count on N cells. -/
noncomputable def sampledWord (F : ℝ → ℝ) (N : ℕ) : List Bool :=
  (List.range N).map (sampledColor F N)

@[simp] theorem sampledWord_length (F : ℝ → ℝ) (N : ℕ) :
    (sampledWord F N).length = N := by simp [sampledWord]

@[simp] theorem sampledWord_getElem (F : ℝ → ℝ) (N i : ℕ)
    (hi : i < (sampledWord F N).length) :
    (sampledWord F N)[i] = sampledColor F N i := by simp [sampledWord]

theorem sampledWord_getElem?_of_lt (F : ℝ → ℝ) (N i : ℕ) (hi : i < N) :
    (sampledWord F N)[i]? = some (sampledColor F N i) := by
  simp [sampledWord, hi]

private theorem sampledPrefix_step {F : ℝ → ℝ} (hF : Monotone F) (hL : LipschitzWith 1 F)
    {N : ℕ} (hN : 0 < N) (i : ℕ) :
    sampledPrefix F N i ≤ sampledPrefix F N (i + 1) ∧
      sampledPrefix F N (i + 1) ≤ sampledPrefix F N i + 1 := by
  let a := (i : ℝ) / (N : ℝ)
  let b := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hab : a ≤ b := by
    dsimp [a, b]
    gcongr
    omega
  have hFab := hF hab
  have hd := hL.dist_le_mul b a
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hFab),
    abs_of_nonneg (sub_nonneg.mpr hab), NNReal.coe_one, one_mul] at hd
  have he : (N : ℝ) * (b - a) = 1 := by
    dsimp [a, b]
    push_cast
    field_simp
    ring
  have hle : (N : ℝ) * F b ≤ (N : ℝ) * F a + 1 := by
    have hd' := mul_le_mul_of_nonneg_left hd hNp.le
    rw [he, mul_sub] at hd'
    linarith
  change ⌊(N : ℝ) * F a⌋ ≤ ⌊(N : ℝ) * F b⌋ ∧
    ⌊(N : ℝ) * F b⌋ ≤ ⌊(N : ℝ) * F a⌋ + 1
  refine ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left hFab hNp.le), ?_⟩
  simpa only [Int.floor_add_one] using Int.floor_le_floor hle

private theorem sampledColor_indicator {F : ℝ → ℝ} (hF : Monotone F)
    (hL : LipschitzWith 1 F) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (if sampledColor F N i then (1 : ℤ) else 0) =
      sampledPrefix F N (i + 1) - sampledPrefix F N i := by
  obtain ⟨h₁, h₂⟩ := sampledPrefix_step hF hL hN i
  simp only [sampledColor, decide_eq_true_eq]
  split <;> omega

/-- Counts for grid intervals are differences of the rounded cumulative counts. -/
theorem sampledColor_card_Ico {F : ℝ → ℝ} (hF : Monotone F) (hL : LipschitzWith 1 F)
    {N : ℕ} (hN : 0 < N) {a b : ℕ} (hab : a ≤ b) :
    (((Finset.Ico a b).filter (fun i => sampledColor F N i)).card : ℤ) =
      sampledPrefix F N b - sampledPrefix F N a := by
  rw [Finset.natCast_card_filter]
  simp_rw [sampledColor_indicator hF hL hN]
  rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
  abel

/-- After dividing by the grid size, interval counts have error at most one cell. -/
theorem sampledColor_card_Ico_error {F : ℝ → ℝ}
    (hF : Monotone F) (hL : LipschitzWith 1 F) {N : ℕ} (hN : 0 < N)
    {a b : ℕ} (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun i => sampledColor F N i)).card : ℝ) / N
      - (F ((b : ℝ) / N) - F ((a : ℝ) / N))| ≤ 1 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let a' := (N : ℝ) * F ((a : ℝ) / N)
  let b' := (N : ℝ) * F ((b : ℝ) / N)
  let c := ((Finset.Ico a b).filter (fun i => sampledColor F N i)).card
  have heq : (c : ℝ) = (⌊b'⌋ : ℝ) - (⌊a'⌋ : ℝ) := by
    have h := sampledColor_card_Ico hF hL hN hab
    change (c : ℤ) = ⌊b'⌋ - ⌊a'⌋ at h
    exact_mod_cast h
  have hbound : |(c : ℝ) - (b' - a')| ≤ 1 := by
    rw [heq, abs_le]
    constructor <;> linarith [Int.floor_le a', Int.floor_le b',
      Int.lt_floor_add_one a', Int.lt_floor_add_one b']
  change |(c : ℝ) / N - (F ((b : ℝ) / N) - F ((a : ℝ) / N))| ≤ 1 / (N : ℝ)
  have hrewrite : (c : ℝ) / N - (F ((b : ℝ) / N) - F ((a : ℝ) / N)) =
      ((c : ℝ) - (b' - a')) / N := by
    dsimp [a', b']
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hNp]
  exact div_le_div_of_nonneg_right hbound hNp.le

private theorem sampledWord_count_true_eq_card (F : ℝ → ℝ) (N : ℕ) :
    (sampledWord F N).count true = ((Finset.range N).filter (fun i => sampledColor F N i)).card := by
  have h := (List.nodup_range (n := N)).card_eq_countP
    (P := fun i => sampledColor F N i)
  have hr : (List.range N).toFinset = Finset.range N := by ext i; simp
  rw [hr] at h
  simpa [sampledWord, List.count_eq_countP, List.countP_map, Function.comp_def] using h.symm

/-- A cumulative count from zero to one half gives an exactly balanced word on an even grid. -/
theorem sampledWord_balanced {F : ℝ → ℝ} (hF : Monotone F) (hL : LipschitzWith 1 F)
    (h₀ : F 0 = 0) (h₁ : F 1 = 1 / 2) (n : ℕ) :
    2 * (sampledWord F (2 * n)).count true = (sampledWord F (2 * n)).length := by
  by_cases hn : n = 0
  · simp [hn, sampledWord]
  have hN : 0 < 2 * n := by omega
  have h := sampledColor_card_Ico hF hL hN (Nat.zero_le (2 * n))
  rw [Nat.Ico_zero_eq_range, ← sampledWord_count_true_eq_card] at h
  have hcast : (((2 * n : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hN.ne'
  have hmul : ((2 * n : ℕ) : ℝ) * (1 / 2) = (n : ℝ) := by push_cast; ring
  rw [sampledPrefix, sampledPrefix, div_self hcast, h₁, hmul, Nat.cast_zero, zero_div, h₀, mul_zero,
    Int.floor_zero, sub_zero, Int.floor_natCast] at h
  rw [sampledWord_length]
  omega

/-- The grid cells in a list of half-open intervals with integer endpoints. -/
def cellsInIntervals : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (a, b) :: intervals => Finset.Ico a b ∪ cellsInIntervals intervals

@[simp] theorem mem_cellsInIntervals (v : List (ℕ × ℕ)) (i : ℕ) :
    i ∈ cellsInIntervals v ↔ ∃ e ∈ v, e.1 ≤ i ∧ i < e.2 := by
  induction v with
  | nil => simp [cellsInIntervals]
  | cons e v ih =>
    rcases e with ⟨a, b⟩
    simp only [cellsInIntervals, Finset.mem_union, Finset.mem_Ico, ih, List.mem_cons,
      or_and_right, exists_or, exists_eq_left]

private theorem disjoint_cellsInIntervals {e : ℕ × ℕ} {v : List (ℕ × ℕ)}
    (h : ∀ d ∈ v, e.2 ≤ d.1) : Disjoint (Finset.Ico e.1 e.2) (cellsInIntervals v) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨d, hd, hdi, _⟩ := (mem_cellsInIntervals _ _).mp hj
  exact (not_le_of_gt (Finset.mem_Ico.mp hi).2) ((h d hd).trans hdi)

/-- Disjoint grid intervals contribute independently to a filtered count. -/
theorem card_filter_cellsInIntervals {v : List (ℕ × ℕ)}
    (hv : v.Pairwise (fun e d : ℕ × ℕ => e.2 ≤ d.1))
    (P : ℕ → Prop) [DecidablePred P] :
    ((cellsInIntervals v).filter P).card =
      (v.map (fun e => ((Finset.Ico e.1 e.2).filter P).card)).sum := by
  induction v with
  | nil => simp [cellsInIntervals]
  | cons e v ih =>
    have hd := List.pairwise_cons.mp hv
    have hdis := disjoint_cellsInIntervals hd.1
    rcases e with ⟨a, b⟩
    simp only [cellsInIntervals, Finset.filter_union, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint
      (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih hd.2]

theorem filter_sampledWord_getElem? {F : ℝ → ℝ} {N : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range N) :
    s.filter (fun i => (sampledWord F N)[i]? = some true) =
      s.filter (fun i => sampledColor F N i) := by
  ext i
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hi
  rw [sampledWord_getElem?_of_lt F N i (Finset.mem_range.mp (hs hi))]
  simp

/-- Normalized filtered counts approximate the sum of the cumulative increments on an
ordered list of disjoint intervals, with error bounded by its number of intervals. -/
theorem sampledColor_cellsInIntervals_error {F : ℝ → ℝ}
    (hF : Monotone F) (hL : LipschitzWith 1 F) {N : ℕ} (hN : 0 < N)
    {v : List (ℕ × ℕ)} (hv : v.Pairwise (fun e d : ℕ × ℕ => e.2 ≤ d.1))
    (hle : ∀ e ∈ v, e.1 ≤ e.2) :
    |(((cellsInIntervals v).filter (fun i => sampledColor F N i)).card : ℝ) / N
      - (v.map (fun e => F ((e.2 : ℝ) / N) - F ((e.1 : ℝ) / N))).sum| ≤
      (v.length : ℝ) / N := by
  induction v with
  | nil => simp [cellsInIntervals]
  | cons e v ih =>
    have hd := List.pairwise_cons.mp hv
    have hdis := disjoint_cellsInIntervals hd.1
    have he := hle e (List.mem_cons_self ..)
    have hle' : ∀ d ∈ v, d.1 ≤ d.2 := fun d h => hle d (List.mem_cons_of_mem _ h)
    have htail := ih hd.2 hle'
    have hhead := sampledColor_card_Ico_error hF hL hN he
    rcases e with ⟨a, b⟩
    simp only [cellsInIntervals, Finset.filter_union, List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.card_union_of_disjoint
      (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Nat.cast_add, add_div, add_sub_add_comm, Nat.cast_succ, add_div]
    exact (abs_add_le _ _).trans (by simpa [add_comm] using add_le_add hhead htail)

/-- The normalized size of a grid mask is the sum of its normalized interval lengths. -/
theorem cellsInIntervals_card_div {N : ℕ} {v : List (ℕ × ℕ)}
    (hv : v.Pairwise (fun e d : ℕ × ℕ => e.2 ≤ d.1)) (hle : ∀ e ∈ v, e.1 ≤ e.2) :
    ((cellsInIntervals v).card : ℝ) / N =
      (v.map (fun e => (e.2 : ℝ) / N - (e.1 : ℝ) / N)).sum := by
  have h := card_filter_cellsInIntervals hv (fun _ => True)
  simp [Nat.card_Ico] at h
  rw [h]
  clear h
  induction v with
  | nil => simp
  | cons e v ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div,
      Nat.cast_sub (hle e (List.mem_cons_self ..)), sub_div]
    rw [ih (List.pairwise_cons.mp hv).2 (fun d hd => hle d (List.mem_cons_of_mem _ hd))]

/-- A bound on imbalance in the grid mask bounds the signed mass of the corresponding
real intervals. -/
theorem sampledColor_cellsInIntervals_signed_bound {F : ℝ → ℝ}
    (hF : Monotone F) (hL : LipschitzWith 1 F) {N C : ℕ} (hN : 0 < N)
    {v : List (ℕ × ℕ)} (hv : v.Pairwise (fun e d : ℕ × ℕ => e.2 ≤ d.1))
    (hle : ∀ e ∈ v, e.1 ≤ e.2)
    (hbal : |2 * (((cellsInIntervals v).filter (fun i => sampledColor F N i)).card : ℤ)
      - (cellsInIntervals v).card| ≤ (C : ℤ)) :
    |2 * (v.map (fun e => F ((e.2 : ℝ) / N) - F ((e.1 : ℝ) / N))).sum
      - (v.map (fun e => (e.2 : ℝ) / N - (e.1 : ℝ) / N)).sum| ≤
      ((C : ℝ) + 2 * (v.length : ℝ)) / N := by
  let p := ((cellsInIntervals v).filter (fun i => sampledColor F N i)).card
  let q := (cellsInIntervals v).card
  let mass := (v.map (fun e => F ((e.2 : ℝ) / N) - F ((e.1 : ℝ) / N))).sum
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcast : |2 * (p : ℝ) - (q : ℝ)| ≤ (C : ℝ) := by
    change |2 * (p : ℤ) - (q : ℤ)| ≤ (C : ℤ) at hbal
    exact_mod_cast hbal
  have hdiv : |2 * ((p : ℝ) / N) - (q : ℝ) / N| ≤ C / (N : ℝ) := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hN']
    exact div_le_div_of_nonneg_right hcast hN'.le
  have herr := sampledColor_cellsInIntervals_error hF hL hN hv hle
  change |(p : ℝ) / N - mass| ≤ (v.length : ℝ) / N at herr
  rw [← cellsInIntervals_card_div (N := N) hv hle]
  change |2 * mass - (q : ℝ) / N| ≤ _
  calc
    _ = |(2 * ((p : ℝ) / N) - (q : ℝ) / N) - 2 * ((p : ℝ) / N - mass)| := by
      congr 1
      ring
    _ ≤ |2 * ((p : ℝ) / N) - (q : ℝ) / N| + 2 * |(p : ℝ) / N - mass| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        abs_add_le (2 * ((p : ℝ) / N) - (q : ℝ) / N) (-(2 * ((p : ℝ) / N - mass)))
    _ ≤ _ := by
      rw [add_div, mul_div_assoc]
      exact add_le_add hdiv (mul_le_mul_of_nonneg_left herr (by norm_num))

end Edt0lWordProblem
