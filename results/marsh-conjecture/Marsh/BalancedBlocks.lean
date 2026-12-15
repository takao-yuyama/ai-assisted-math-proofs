import Mathlib

/-!
# Balanced lattice digitization by nine-letter blocks

The letters `a,b,c` have displacements `(1,0),(0,1),(-1,-1)`.
The Boolean coordinate `false` denotes the first coordinate, and `true`
denotes the second. All bounds on a word prefix are in lattice units.
-/

namespace Marsh.BalancedBlocks

inductive Letter where
  | a | b | c
  deriving DecidableEq, Repr

def coord (d : Bool) (w : List Letter) : ℤ :=
  (w.count (if d then .b else .a) : ℤ) - w.count .c

theorem coord_append (d : Bool) (u v : List Letter) :
    coord d (u++v) = coord d u + coord d v := by simp [coord]; ring

theorem coord_abs_le (d : Bool) (w : List Letter) : |coord d w| ≤ w.length := by
  have h₁ := List.count_le_length (l := w) (a := if d then .b else .a)
  have h₂ := List.count_le_length (l := w) (a := .c)
  unfold coord
  rw [abs_le]
  omega

def block (x y : ℤ) : List Letter :=
  List.replicate (3 + 2*x-y).toNat .a ++
  List.replicate (3-x+2*y).toNat .b ++
  List.replicate (3-x-y).toNat .c

theorem block_specs (x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    (block x y).length = 9 ∧ coord false (block x y) = 3*x ∧ coord true (block x y) = 3*y := by
  have ha : 0 ≤ 3+2*x-y := by omega
  have hb : 0 ≤ 3-x+2*y := by omega
  have hc : 0 ≤ 3-x-y := by omega
  simp only [block, List.length_append, List.length_replicate, coord, Bool.false_eq_true,
    ↓reduceIte, List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq,
    Nat.add_zero, Nat.zero_add]
  omega

/-- The first `k` rounded displacements, expanded in their time order. -/
def word (Z : Bool → ℕ → ℤ) : ℕ → List Letter
  | 0 => []
  | k+1 => word Z k ++ block (Z false (k+1) - Z false k) (Z true (k+1) - Z true k)

def StepBound (Z : Bool → ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ d k, k < n → -1 ≤ Z d (k+1)-Z d k ∧ Z d (k+1)-Z d k ≤ 1

theorem word_specs (Z : Bool → ℕ → ℤ) (n : ℕ) (steps : StepBound Z n) :
    (word Z n).length = 9*n ∧ ∀ d, coord d (word Z n) = 3*(Z d n - Z d 0) := by
  induction n with
  | zero => simp [word, coord]
  | succ k ih =>
    obtain ⟨hlen, hc⟩ := ih (fun d j hj => steps d j (Nat.lt_succ_of_lt hj))
    obtain ⟨hblk, hx, hy⟩ := block_specs _ _ (steps false k (Nat.lt_succ_self _))
      (steps true k (Nat.lt_succ_self _))
    constructor
    · simp only [word, List.length_append, hlen, hblk]
      omega
    · intro d
      rw [word, coord_append, hc]
      cases d <;> first | rw [hx]; ring | rw [hy]; ring

theorem earlier_word (Z : Bool → ℕ → ℤ) {k n : ℕ} (hk : k ≤ n) :
    ∃ v, word Z n = word Z k ++ v := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨[], by simp⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | h
    · exact ⟨[], by simp⟩
    obtain ⟨v,hv⟩ := ih (by omega)
    exact ⟨v ++ _, by rw [word, hv, List.append_assoc]⟩

/-- Any symbol prefix is at most eight lattice units in each coordinate
from its preceding complete block boundary. -/
theorem prefix_near_grid (Z : Bool → ℕ → ℤ) {n i : ℕ} (steps : StepBound Z n) (hi : i ≤ 9*n)
    (d : Bool) :
    |coord d ((word Z n).take i) - 3*(Z d (i/9) - Z d 0)| ≤ 8 := by
  let k := i/9
  have hk : k ≤ n := by dsimp [k]; omega
  obtain ⟨v,hv⟩ := earlier_word Z hk
  obtain ⟨hlen, hpos⟩ := word_specs Z k (fun d j hj => steps d j (hj.trans_le hk))
  have hi' : (word Z k).length + i%9 = i := by rw [hlen]; dsimp [k]; omega
  have htake : (word Z n).take i = word Z k ++ v.take (i%9) := by
    rw [hv, ← hi', List.take_length_add_append, hi']
  rw [htake, coord_append, hpos]
  change |3*(Z d k - Z d 0) + _ - 3*(Z d k-Z d 0)| ≤ 8
  rw [add_sub_cancel_left]
  have hcoord := coord_abs_le d (v.take (i%9))
  have hlen' := List.length_take_le (i%9) v
  omega

theorem count_all (w : List Letter) : w.count .a + w.count .b + w.count .c = w.length := by
  induction w with
  | nil => simp
  | cons ch w ih =>
    cases ch <;> simp_all <;> omega

theorem counts_of_closed (Z : Bool → ℕ → ℤ) (n : ℕ) (steps : StepBound Z n)
    (closed : ∀ d, Z d n = Z d 0) :
    (word Z n).count .a = 3*n ∧ (word Z n).count .b = 3*n ∧ (word Z n).count .c = 3*n := by
  obtain ⟨hlen, hc⟩ := word_specs Z n steps
  have hx := hc false
  have hy := hc true
  simp [coord, closed] at hx hy
  have := count_all (word Z n)
  omega

/-- Scaled real coordinate at a block gridpoint, before rounding. -/
noncomputable def gridValue (f : ℝ → ℝ) (K : ℝ) (n k : ℕ) : ℝ :=
  ((n:ℝ)/(K+1)) * (f ((k:ℝ)/n) - f 0)

noncomputable def rounded (g : Bool → ℝ → ℝ) (K : ℝ) (n : ℕ) (d : Bool) (k : ℕ) : ℤ :=
  ⌊gridValue (g d) K n k⌋

def LipOnUnit (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |f s-f t| ≤ K*|s-t|

theorem unit_fraction {i n : ℕ} (hi : i ≤ n) (hn : 0 < n) : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  exact ⟨by positivity, by rw [div_le_iff₀ h, one_mul]; exact_mod_cast hi⟩

theorem rounded_steps (g : Bool → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    (lip : ∀ d, LipOnUnit (g d) K) : StepBound (rounded g K n) n := by
  intro d k hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv := lip d _ (unit_fraction hk hn) _ (unit_fraction hk.le hn)
  have hdt : |((k+1:ℕ):ℝ)/n-(k:ℝ)/n| = 1/(n:ℝ) := by
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  rw [hdt] at hv
  have delt : |gridValue (g d) K n (k+1) - gridValue (g d) K n k| ≤ 1 := by
    unfold gridValue
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    calc
      (n:ℝ)/(K+1) * (K*(1/(n:ℝ))) = K/(K+1) := by field_simp
      _ ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hl,hu⟩ := abs_le.mp delt
  have h₁ := Int.floor_mono (show gridValue (g d) K n (k+1) ≤ gridValue (g d) K n k + 1 from by linarith)
  have h₂ := Int.floor_mono (show gridValue (g d) K n k ≤ gridValue (g d) K n (k+1) + 1 from by linarith)
  rw [Int.floor_add_one] at h₁ h₂
  unfold rounded
  omega

theorem parameter_gap {i n : ℕ} (hn : 0 < n) :
    |((i/9:ℕ):ℝ)/n - (i:ℝ)/(9*n)| ≤ 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : 9*((i/9:ℕ):ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 9*(i/9) ≤ i by omega)
  have h₂ : (i:ℝ) ≤ 9*((i/9:ℕ):ℝ) + 9 := by exact_mod_cast (show i ≤ 9*(i/9)+9 by omega)
  have eq : ((i/9:ℕ):ℝ)/n - (i:ℝ)/(9*n) = (9*((i/9:ℕ):ℝ)-(i:ℝ))/(9*n) := by
    field_simp
  rw [eq, abs_div, abs_of_nonpos (by linarith), abs_of_nonneg (by positivity)]
  calc
    _ ≤ (9:ℝ)/(9*n) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

theorem grid_interpolation_error (f : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) {i n : ℕ}
    (hn : 0 < n) (hi : i ≤ 9*n) (lip : LipOnUnit f K) :
    |3*gridValue f K n (i/9) -
      (3*(n:ℝ)/(K+1))*(f ((i:ℝ)/(9*n)) - f 0)| ≤ 3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsmall := lip _ (unit_fraction (show i/9 ≤ n by omega) hn) _
    (by simpa using unit_fraction hi (show 0 < 9*n by omega))
  have hsmall' := hsmall.trans (mul_le_mul_of_nonneg_left (parameter_gap (i := i) hn) hK)
  have h :
      3*gridValue f K n (i/9) - (3*(n:ℝ)/(K+1))*(f ((i:ℝ)/(9*n)) - f 0) =
      (3*(n:ℝ)/(K+1)) * (f (((i/9:ℕ):ℝ)/n) - f ((i:ℝ)/(9*n))) := by
    unfold gridValue
    ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*(n:ℝ)/(K+1))]
  apply (mul_le_mul_of_nonneg_left hsmall' (by positivity)).trans
  calc
    _ = 3*K/(K+1) := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

/-- At each of the `9n+1` possible symbol boundaries the total coordinate
error is bounded by eight from the partial block, three from rounding, and
three from the move of the continuous target within the block. -/
theorem prefix_error (g : Bool → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    (lip : ∀ d, LipOnUnit (g d) K) {i : ℕ} (hi : i ≤ 9*n) (d : Bool) :
    |(coord d ((word (rounded g K n) n).take i) : ℝ) -
      (3*(n:ℝ)/(K+1))*(g d ((i:ℝ)/(9*n)) - g d 0)| ≤ 14 := by
  let Z := rounded g K n
  have hz : Z d 0 = 0 := by simp [Z, rounded, gridValue]
  have lattice := prefix_near_grid Z (rounded_steps g hK hn lip) hi d
  rw [hz, sub_zero] at lattice
  have h₁ : |(coord d ((word Z n).take i) : ℝ) - 3*(Z d (i/9) : ℝ)| ≤ 8 := by
    exact_mod_cast lattice
  let v := gridValue (g d) K n (i/9)
  have h₂ : |3*(Z d (i/9) : ℝ) - 3*v| ≤ 3 := by
    change |3*(⌊v⌋ : ℝ) - 3*v| ≤ 3
    rw [abs_le]
    constructor <;> linarith [Int.floor_le v, Int.lt_floor_add_one v]
  have h₃ := grid_interpolation_error (g d) hK hn hi (lip d)
  obtain ⟨lo₁,hi₁⟩ := abs_le.mp h₁
  obtain ⟨lo₂,hi₂⟩ := abs_le.mp h₂
  obtain ⟨lo₃,hi₃⟩ := abs_le.mp h₃
  dsimp [v] at lo₂ hi₂
  change |(coord d ((word Z n).take i) : ℝ) - _| ≤ 14
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def latticePoint (w : List Letter) (i : ℕ) : ℝ × ℝ :=
  ((coord false (w.take i) : ℝ), (coord true (w.take i) : ℝ))

theorem lattice_unit_step (w : List Letter) {i : ℕ} (hi : i < w.length) :
    ‖latticePoint w (i+1) - latticePoint w i‖ ≤ 1 := by
  have inc (d : Bool) :
      |(coord d (w.take (i+1)) : ℝ) - (coord d (w.take i) : ℝ)| ≤ 1 := by
    rw [List.take_succ_eq_append_getElem hi, coord_append, Int.cast_add, add_sub_cancel_left]
    exact_mod_cast (show |coord d [w[i]]| ≤ (1:ℤ) from coord_abs_le d [w[i]])
  exact max_le (inc false) (inc true)

noncomputable def scale (K : ℝ) : ℝ := 1/(3*(K+1))

theorem scale_pos {K : ℝ} (hK : 0 ≤ K) : 0 < scale K := by unfold scale; positivity

/-- A balanced word of every length `9n`, `n>0`, tracks the given closed
plane curve with error 14 for the product (maximum) norm. Its spatial scale
is positive, depends only on the given Lipschitz bound, and is independent
of `n`. The planar path uses the usual three MIX increments. -/
theorem balanced_digitization (γ : ℝ → ℝ × ℝ) {K : ℝ} (hK : 0 ≤ K) (closed : γ 1 = γ 0)
    (lip : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ s-γ t‖ ≤ K*|s-t|)
    {n : ℕ} (hn : 0 < n) :
    ∃ w : List Letter, w.length = 9*n ∧
      w.count .a = 3*n ∧ w.count .b = 3*n ∧ w.count .c = 3*n ∧
      (∀ i < w.length, ‖latticePoint w (i+1) - latticePoint w i‖ ≤ 1) ∧
      ∀ i ≤ w.length, ‖latticePoint w i -
        (scale K * (w.length:ℝ)) • (γ ((i:ℝ)/w.length) - γ 0)‖ ≤ 14 := by
  let g (d : Bool) (t : ℝ) := if d then (γ t).2 else (γ t).1
  have glip (d : Bool) : LipOnUnit (g d) K := by
    intro s hs t ht
    have h := lip s hs t ht
    change max |(γ s).1-(γ t).1| |(γ s).2-(γ t).2| ≤ K*|s-t| at h
    cases d
    · exact (le_max_left ..).trans h
    · exact (le_max_right ..).trans h
  let Z := rounded g K n
  have zclosed (d : Bool) : Z d n = Z d 0 := by simp [Z, rounded, gridValue, hn.ne', g, closed]
  have steps := rounded_steps g hK hn glip
  obtain ⟨ha,hb,hc⟩ := counts_of_closed Z n steps zclosed
  have hlen := (word_specs Z n steps).1
  refine ⟨word Z n, hlen, ha, hb, hc, fun _ hi => lattice_unit_step _ hi, ?_⟩
  intro i hi
  rw [hlen] at hi ⊢
  push_cast
  have coef : scale K * (9*(n:ℝ)) = 3*n/(K+1) := by
    rw [scale, one_div, mul_inv_rev]
    ring
  rw [coef]
  exact max_le (prefix_error g hK hn glip hi false) (prefix_error g hK hn glip hi true)

#print axioms balanced_digitization

def neutralPad : ℕ → List Letter
  | 0 => []
  | r+1 => neutralPad r ++ [.a, .b, .c]

theorem pad_specs (r : ℕ) :
    (neutralPad r).length = 3*r ∧ ∀ ch, (neutralPad r).count ch = r := by
  induction r with
  | zero => simp [neutralPad]
  | succ r ih =>
    obtain ⟨hsize, hcnt⟩ := ih
    constructor
    · simp [neutralPad, hsize]; omega
    · intro ch
      cases ch <;> simp [neutralPad, hcnt]

noncomputable def pathTarget (γ : ℝ → ℝ × ℝ) (A : ℝ) (N i : ℕ) : ℝ × ℝ :=
  (A*(N:ℝ)) • (γ ((i:ℝ)/N) - γ 0)

theorem scale_times_lip {K : ℝ} (hK : 0 ≤ K) : scale K * K ≤ 1/3 := by
  have h : 0 < 3*(K+1) := by positivity
  rw [scale, one_div, inv_mul_eq_div, div_le_div_iff₀ h (by norm_num)]
  linarith

/-- Lengthening the word changes the scaled target by at most two
Lipschitz travel errors for every prefix before the old end. -/
theorem target_length_change (γ : ℝ → ℝ × ℝ) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (lip : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ s-γ t‖ ≤ K*|s-t|)
    {i M N : ℕ} (hi : i ≤ M) (hmn : M ≤ N) (hN : 0 < N) :
    ‖pathTarget γ A N i - pathTarget γ A M i‖ ≤ 2*A*K*((N:ℝ)-M) := by
  by_cases hm : M = 0
  · subst M
    have hzero : i = 0 := by omega
    subst i
    simp only [pathTarget, Nat.cast_zero, zero_div, sub_self, smul_zero, mul_zero, norm_zero,
      sub_zero]
    positivity
  have hm' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have hdiff : 0 ≤ (N:ℝ)-M := sub_nonneg.mpr (by exact_mod_cast hmn)
  let u := (i:ℝ)/M
  let v := (i:ℝ)/N
  have hu : u ∈ Set.Icc (0:ℝ) 1 := unit_fraction hi (by omega)
  have hv : v ∈ Set.Icc (0:ℝ) 1 := unit_fraction (hi.trans hmn) hN
  have huv : v ≤ u := div_le_div_of_nonneg_left (Nat.cast_nonneg i) hm' (by exact_mod_cast hmn)
  have time_error : (M:ℝ)*|v-u| ≤ (N:ℝ)-M := by
    rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    calc
      _ = v*((N:ℝ)-M) := by dsimp [u,v]; field_simp; ring
      _ ≤ 1*((N:ℝ)-M) := mul_le_mul_of_nonneg_right hv.2 hdiff
      _ = _ := one_mul _
  have h₀ : ‖γ v - γ 0‖ ≤ K := by
    have h := lip v hv 0 ⟨le_rfl, zero_le_one⟩
    rw [sub_zero, abs_of_nonneg hv.1] at h
    simpa using h.trans (mul_le_mul_of_nonneg_left hv.2 hK)
  have hid : pathTarget γ A N i - pathTarget γ A M i =
      (A*(M:ℝ)) • (γ v - γ u) + (A*((N:ℝ)-M)) • (γ v - γ 0) := by
    change (A*(N:ℝ)) • (γ v - γ 0) - (A*(M:ℝ)) • (γ u - γ 0) = _
    rw [mul_sub, sub_smul]
    simp only [smul_sub]
    abel
  rw [hid]
  calc
    _ ≤ ‖(A*(M:ℝ)) • (γ v-γ u)‖ + ‖(A*((N:ℝ)-M)) • (γ v-γ 0)‖ := norm_add_le _ _
    _ ≤ (A*(M:ℝ))*(K*|v-u|) + (A*((N:ℝ)-M))*K := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA hm'.le),
        abs_of_nonneg (mul_nonneg hA hdiff)]
      exact add_le_add (mul_le_mul_of_nonneg_left (lip v hv u hu) (mul_nonneg hA hm'.le))
        (mul_le_mul_of_nonneg_left h₀ (mul_nonneg hA hdiff))
    _ = (A*K)*((M:ℝ)*|v-u|)+(A*((N:ℝ)-M))*K := by ring
    _ ≤ (A*K)*((N:ℝ)-M)+(A*((N:ℝ)-M))*K :=
      add_le_add (mul_le_mul_of_nonneg_left time_error (mul_nonneg hA hK)) le_rfl
    _ = _ := by ring

theorem target_near_end (γ : ℝ → ℝ × ℝ) {K A : ℝ} (hA : 0 ≤ A)
    (closed : γ 1 = γ 0)
    (lip : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ s-γ t‖ ≤ K*|s-t|)
    {i N : ℕ} (hi : i ≤ N) (hn : 0 < N) :
    ‖pathTarget γ A N i‖ ≤ (A*K)*((N:ℝ)-i) := by
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hv := unit_fraction hi hn
  have h := lip _ hv 1 ⟨zero_le_one, le_rfl⟩
  rw [closed, abs_of_nonpos (sub_nonpos.mpr hv.2)] at h
  rw [pathTarget, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA hn'.le)]
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg hA hn'.le)).trans_eq
  field_simp
  ring

/-- Every positive multiple of three is available by adding at most two
neutral triples. The time rescaling of the old prefixes costs at most four
additional lattice units. -/
theorem balanced_all_lengths (γ : ℝ → ℝ × ℝ) {K : ℝ} (hK : 0 ≤ K) (closed : γ 1 = γ 0)
    (lip : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ s-γ t‖ ≤ K*|s-t|)
    {m : ℕ} (hm : 0 < m) :
    ∃ w : List Letter, w.length = 3*m ∧
      w.count .a = m ∧ w.count .b = m ∧ w.count .c = m ∧
      (∀ i < w.length, ‖latticePoint w (i+1) - latticePoint w i‖ ≤ 1) ∧
      ∀ i ≤ w.length, ‖latticePoint w i - pathTarget γ (scale K) w.length i‖ ≤ 18 := by
  let n := m/3
  let r := m%3
  have base : ∃ u : List Letter, u.length = 9*n ∧ u.count .a=3*n ∧ u.count .b=3*n ∧
      u.count .c=3*n ∧ ∀ i ≤ u.length, ‖latticePoint u i-pathTarget γ (scale K) u.length i‖ ≤ 14 := by
    by_cases hn : 0<n
    · obtain ⟨u,hlen,ha,hb,hc,_,fit⟩ := balanced_digitization γ hK closed lip hn
      exact ⟨u, hlen, ha, hb, hc, fit⟩
    · have h : n=0 := by omega
      refine ⟨[], by simp [h], by simp [h], by simp [h], by simp [h], ?_⟩
      simp [latticePoint, coord, pathTarget]
  obtain ⟨u,hu,ha,hb,hc,fit⟩ := base
  let v := neutralPad r
  let N := (u++v).length
  have sumlen : N = u.length + 3*r := by simp [N, v, (pad_specs r).1]
  have hN : N = 3*m := by dsimp [n,r] at hu sumlen; omega
  have positive : 0 < N := by omega
  have uge : u.length ≤ N := by omega
  have hd₆ : (N:ℝ) - u.length ≤ 6 := by
    have h : N ≤ u.length+6 := by dsimp [r] at sumlen; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show N ≤ 6+u.length by omega))
  have small (d : ℝ) (d₀ : 0 ≤ d) (d₆ : d ≤ 6) : (scale K*K)*d ≤ 2 := by
    calc
      _ ≤ (1/3:ℝ)*6 := mul_le_mul (scale_times_lip hK) d₆ d₀ (by norm_num)
      _ = _ := by norm_num
  have cnt (ch : Letter) (hch : u.count ch = 3*n) : (u++v).count ch = m := by
    rw [List.count_append, hch, show v.count ch = r from (pad_specs r).2 ch]
    dsimp [n,r]
    omega
  refine ⟨u++v, hN, cnt _ ha, cnt _ hb, cnt _ hc, fun _ h => lattice_unit_step _ h, ?_⟩
  intro i hi
  change ‖latticePoint (u++v) i - pathTarget γ (scale K) N i‖ ≤ 18
  change i ≤ N at hi
  by_cases before : i ≤ u.length
  · have pt : latticePoint (u++v) i = latticePoint u i := by
      simp [latticePoint, List.take_append_of_le_length before]
    rw [pt]
    have old := fit i before
    have dt := target_length_change γ hK (scale_pos hK).le lip before uge positive
    have d₀ : 0 ≤ (N:ℝ) - u.length := sub_nonneg.mpr (by exact_mod_cast uge)
    have err := small _ d₀ hd₆
    have tri := dist_triangle (latticePoint u i) (pathTarget γ (scale K) u.length i)
      (pathTarget γ (scale K) N i)
    simp only [dist_eq_norm] at tri
    rw [norm_sub_rev (pathTarget γ (scale K) u.length i)] at tri
    linarith
  · have past : u.length ≤ i := by omega
    have htake : (u++v).take i = u ++ v.take (i-u.length) := by
      rw [List.take_append, List.take_of_length_le past]
    have zero (d : Bool) : coord d u = 0 := by cases d <;> simp [coord, ha, hb, hc]
    have hsmall (d : Bool) : |(coord d ((u++v).take i) : ℝ)| ≤ 6 := by
      rw [htake, coord_append, zero, zero_add]
      have h := coord_abs_le d (v.take (i-u.length))
      have hv := List.length_take_le (i-u.length) v
      have hgap : i-u.length ≤ 6 := by dsimp [r] at sumlen; omega
      exact_mod_cast (show |coord d (v.take (i-u.length))| ≤ 6 by omega)
    have hp : ‖latticePoint (u++v) i‖ ≤ 6 := max_le (hsmall false) (hsmall true)
    have ht := target_near_end γ (scale_pos hK).le closed lip hi positive
    have d₀ : 0 ≤ (N:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hi)
    have d₆ : (N:ℝ)-i ≤ 6 := by
      have h : (u.length:ℝ) ≤ i := by exact_mod_cast past
      linarith
    exact (norm_sub_le _ _).trans (by linarith [small _ d₀ d₆])

#print axioms balanced_all_lengths

end Marsh.BalancedBlocks
