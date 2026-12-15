import Marsh.EqualChordMass
import Marsh.ReturnForks

/-!
# From rounded grid words to the two long-return estimates

All masses use a parameter circle of length one. The step bound uses the
max norm on `ℝ × ℝ`, in which each of the MIX letters has norm one. A return
is an interval of letter positions with a concrete common lattice displacement.
-/
namespace Marsh.ReturnRadial

open Set Filter MeasureTheory
open scoped Topology BigOperators
open Marsh.EqualChordMass Marsh.ReturnForks

abbrev Plane := ℝ × ℝ

/-- An arbitrary word walk with one unit of displacement available per letter. -/
structure GridWord where
  size : ℕ
  positive : 0 < size
  point : ℕ → Plane
  step : ∀ j < size, ‖point (j+1) - point j‖ ≤ 1

namespace GridWord

variable (g : GridWord)

noncomputable def time (j : ℕ) : ℝ := (j : ℝ) / g.size

theorem size_pos : (0:ℝ) < g.size := Nat.cast_pos.mpr g.positive

theorem time_monotone : Monotone g.time := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) g.size_pos.le

theorem time_strict : StrictMono g.time := fun _ _ h =>
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) g.size_pos

theorem time_mem {j : ℕ} (hj : j ≤ g.size) : g.time j ∈ Icc 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) g.size_pos.le, (div_le_one g.size_pos).mpr (Nat.cast_le.mpr hj)⟩

theorem segment_bound {a b : ℕ} (hab : a ≤ b) (hb : b ≤ g.size) :
    ‖g.point b - g.point a‖ ≤ (b : ℝ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hd := dist_triangle (g.point (b+1)) (g.point b) (g.point a)
    simp only [dist_eq_norm] at hd
    have hu := g.step b (by omega)
    have hl := ih (by omega)
    push_cast
    linarith

/-- In lattice units, every vertex is within `C` of the scaled radial path. -/
def Fits (γ : ℝ → Plane) (α C : ℝ) : Prop :=
  ∀ j ≤ g.size, ‖g.point j - (α * g.size) • (γ (g.time j) - γ 0)‖ ≤ C

/-- A chord with endpoints read off the grid has at most two endpoint errors. -/
theorem chord_error {γ : ℝ → Plane} {α C : ℝ} (hfit : g.Fits γ α C)
    {a b : ℕ} (ha : a ≤ g.size) (hb : b ≤ g.size) :
    ‖(α * g.size) • (γ (g.time b) - γ (g.time a)) - (g.point b - g.point a)‖ ≤ 2 * C := by
  let scale := α * g.size
  let err (j : ℕ) := g.point j - scale • (γ (g.time j) - γ 0)
  have id : scale • (γ (g.time b) - γ (g.time a)) - (g.point b - g.point a) = err a - err b := by
    dsimp [err]
    simp only [smul_sub]
    abel
  change ‖scale • _ - _‖ ≤ _
  rw [id]
  exact (norm_sub_le _ _).trans (by linarith [hfit a ha, hfit b hb] : ‖err a‖ + ‖err b‖ ≤ 2*C)

end GridWord

/-- The long, pairwise internally disjoint first returns of one label. Empty
labels have common vector zero. All lengths and the threshold count letters. -/
structure GridReturns (g : GridWord) (cutoff : ℕ) where
  index : Finset ℕ
  first : ℕ → ℕ
  last : ℕ → ℕ
  inside : ∀ i ∈ index, first i < last i ∧ last i ≤ g.size
  separate : ∀ i ∈ index, ∀ j ∈ index, i ≠ j → last i ≤ first j ∨ last j ≤ first i
  long : ∀ i ∈ index, cutoff ≤ last i - first i
  kept : ℕ → ℕ
  kept_le : ∀ i ∈ index, kept i ≤ last i - first i
  vector : Plane
  common : ∀ i ∈ index, g.point (last i) - g.point (first i) = vector
  zero_if_empty : index = ∅ → vector = 0

namespace GridReturns

variable {g : GridWord} {cutoff : ℕ} (R : GridReturns g cutoff)

noncomputable def arc (i : ℕ) : ℝ × ℝ := (g.time (R.first i), g.time (R.last i))

noncomputable def width (i : ℕ) : ℝ := (R.arc i).2 - (R.arc i).1

theorem width_eq {i : ℕ} (hi : i ∈ R.index) :
    R.width i = ((R.last i - R.first i : ℕ) : ℝ) / g.size := by
  dsimp [width, arc, GridWord.time]
  rw [Nat.cast_sub (R.inside i hi).1.le, sub_div]

theorem norm_le_width {i : ℕ} (hi : i ∈ R.index) : ‖R.vector‖ / g.size ≤ R.width i := by
  rw [R.width_eq hi, Nat.cast_sub (R.inside i hi).1.le, ← R.common i hi]
  exact div_le_div_of_nonneg_right (g.segment_bound (R.inside i hi).1.le (R.inside i hi).2) g.size_pos.le

theorem width_le_one {i : ℕ} (hi : i ∈ R.index) : R.width i ≤ 1 := by
  have h := R.inside i hi
  have hb := (g.time_mem h.2).2
  have ha := (g.time_mem (h.1.le.trans h.2)).1
  dsimp [width, arc]
  linarith

private theorem arc_inj : Set.InjOn R.arc (R.index : Set ℕ) := by
  intro i hi j hj he
  by_contra hne
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  have h₁ := g.time_strict (R.inside i hi).1
  have h₂ := g.time_strict (R.inside j hj).1
  change g.time (R.first i) = g.time (R.first j) at hl
  change g.time (R.last i) = g.time (R.last j) at hr
  rcases R.separate i hi j hj hne with h | h <;> linarith [g.time_monotone h]

/-- Any subfamily is an actual finite packing of positive parameter intervals. -/
noncomputable def packing (s : Finset ℕ) (hs : s ⊆ R.index) : Packing 1 where
  tiles := s.image R.arc
  positive := by
    rintro I hI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    exact g.time_strict (R.inside i (hs hi)).1
  within := by
    rintro I hI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    have h := R.inside i (hs hi)
    exact ⟨(g.time_mem (h.1.le.trans h.2)).1, (g.time_mem h.2).2⟩
  disjoint := by
    rintro I hI J hJ hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hJ
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rcases R.separate i (hs hi) j (hs hj) (fun h => hne (congrArg R.arc h)) with h | h
    · exact (not_lt_of_ge (g.time_monotone h)) (ht'.1.trans ht.2)
    · exact (not_lt_of_ge (g.time_monotone h)) (ht.1.trans ht'.2)

theorem packing_mass (s : Finset ℕ) (hs : s ⊆ R.index) :
    (R.packing s hs).mass = ∑ i ∈ s, R.width i := by
  classical
  unfold Packing.mass packing width
  rw [Finset.sum_image]
  exact fun _ hi _ hj => R.arc_inj (hs hi) (hs hj)

theorem total_width : ∑ i ∈ R.index, R.width i ≤ 1 := by
  let A := R.packing R.index (Finset.Subset.refl _)
  rw [← R.packing_mass R.index (Finset.Subset.refl _), ← A.volume_cover]
  simpa [Real.volume_real_Icc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using
    measureReal_mono (μ := volume) A.cover_subset (by simp [Real.volume_Icc])

/-- Convert concrete letter counts and endpoints to the data of the tree
sampler without identifying distinct touching intervals or assuming an arity bound. -/
noncomputable def row : LongReturns where
  index := R.index
  width := R.width
  retained i := (R.kept i : ℝ) / g.size
  latticeNorm := ‖R.vector‖
  normalizedNorm := ‖R.vector‖ / g.size
  normalized_range := by
    refine ⟨div_nonneg (norm_nonneg _) g.size_pos.le, ?_⟩
    by_cases h : R.index.Nonempty
    · obtain ⟨i, hi⟩ := h
      exact (R.norm_le_width hi).trans (R.width_le_one hi)
    · rw [R.zero_if_empty (Finset.not_nonempty_iff_eq_empty.mp h)]
      simp
  normalized_le _ := R.norm_le_width
  width_sum := R.total_width
  retained_nonneg _ _ := div_nonneg (Nat.cast_nonneg _) g.size_pos.le
  retained_le i hi := by
    rw [R.width_eq hi]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (R.kept_le i hi)) g.size_pos.le

/-- The common vector in curve units rather than letter units. -/
noncomputable def scaledVector (α : ℝ) : Plane := (α * g.size)⁻¹ • R.vector

theorem norm_scaled {α : ℝ} (hα : 0 < α) : ‖R.scaledVector α‖ = ‖R.vector‖ / (α * g.size) := by
  have hs := mul_pos hα g.size_pos
  rw [scaledVector, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  ring

theorem per_arc_error {γ : ℝ → Plane} {α C : ℝ} (hα : 0 < α) (hfit : g.Fits γ α C)
    {i : ℕ} (hi : i ∈ R.index) :
    ‖γ (R.arc i).2 - γ (R.arc i).1 - R.scaledVector α‖ ≤ (2*C) / (α * g.size) := by
  let s := α * g.size
  have hs : 0 < s := mul_pos hα g.size_pos
  have h := R.inside i hi
  have he := g.chord_error hfit (h.1.le.trans h.2) h.2
  rw [R.common i hi] at he
  apply (le_div_iff₀ hs).mpr
  rw [mul_comm, ← Real.norm_of_nonneg hs.le, ← norm_smul, smul_sub]
  have hv : s • R.scaledVector α = R.vector := by
    change s • s⁻¹ • R.vector = _
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hv]
  exact he

theorem relative_chord_error {γ : ℝ → Plane} {α C : ℝ} (hα : 0 < α) (hfit : g.Fits γ α C)
    (hvec : 0 < ‖R.vector‖) {i : ℕ} (hi : i ∈ R.index) :
    ‖γ (R.arc i).2 - γ (R.arc i).1 - R.scaledVector α‖ ≤
      ((2*C) / ‖R.vector‖) * ‖R.scaledVector α‖ := by
  apply (R.per_arc_error hα hfit hi).trans_eq
  rw [R.norm_scaled hα]
  field_simp

theorem normalized_eq {α : ℝ} (hα : 0 < α) : ‖R.scaledVector α‖ = R.row.normalizedNorm / α := by
  rw [R.norm_scaled hα]
  change ‖R.vector‖ / (α * g.size) = (‖R.vector‖ / g.size) / α
  ring

/-- A short-arc return of bounded lattice displacement contains only a bounded
number of letters. The bound is uniform in the word, the threshold and the node. -/
theorem short_letters_bound {r : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 1, 1 ≤ r t) {α C : ℝ}
    (hα : 0 < α) (fits : g.Fits (radial (2*Real.pi) r) α C)
    {i : ℕ} (hi : i ∈ R.index) (hshort : R.width i ≤ 1/2) :
    (2*α) * ((R.last i-R.first i : ℕ) : ℝ) ≤ ‖R.vector‖ + 2*C := by
  let a := (R.arc i).1
  let b := (R.arc i).2
  let z := radial (2*Real.pi) r b - radial (2*Real.pi) r a
  have h := R.inside i hi
  have ha := g.time_mem (h.1.le.trans h.2)
  have hb := g.time_mem h.2
  have hpos : a ≤ b := g.time_monotone h.1.le
  have hang : (2*Real.pi)*(b-a) ≤ Real.pi := by
    change b-a ≤ 1/2 at hshort
    nlinarith only [mul_le_mul_of_nonneg_right hshort Real.pi_pos.le]
  have hrad : 2 * R.width i ≤ ‖z‖ := by
    change 2 * (b-a) ≤ ‖radial (2*Real.pi) r b - radial (2*Real.pi) r a‖
    simpa only [show (2*Real.pi)/Real.pi = 2 by field_simp] using
      radial_chord_lower (by positivity : 0 < 2*Real.pi) hpos hang (hr _ ha) (hr _ hb)
  have hE := g.chord_error fits (h.1.le.trans h.2) h.2
  rw [R.common i hi] at hE
  let scale := α * g.size
  have hscale : 0 < scale := mul_pos hα g.size_pos
  change ‖scale • z - R.vector‖ ≤ 2*C at hE
  have hU : scale * ‖z‖ ≤ 2*C + ‖R.vector‖ := by
    rw [← norm_smul_of_nonneg hscale.le]
    have ht := norm_add_le (scale • z - R.vector) R.vector
    simpa using ht.trans (add_le_add hE le_rfl)
  have hL := mul_le_mul_of_nonneg_left hrad hscale.le
  have hl : (g.size : ℝ) * R.width i = ((R.last i - R.first i : ℕ) : ℝ) := by
    rw [R.width_eq hi, mul_div_cancel₀ _ g.size_pos.ne']
  dsimp [scale] at hU hL
  rw [← hl]
  nlinarith

end GridReturns

/-- The intermediate-displacement estimate works for any selected returns, including ones below
the moving threshold. The endpoints alone witness the packing. -/
theorem grid_intermediate_returns (g : ℕ → GridWord) {cutoff : ℕ → ℕ}
    (R : (n : ℕ) → GridReturns (g n) (cutoff n))
    {r : ℝ → ℝ} (pieces : AffinePieces 1 r) (hr : ∀ t ∈ Icc 0 1, 1 ≤ r t)
    {K α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      ‖radial (2*Real.pi) r b - radial (2*Real.pi) r a‖ ≤ K*(b-a))
    (fits : ∀ n, (g n).Fits (radial (2*Real.pi) r) α C)
    (k : ℕ → ℕ) (hd : Tendsto (fun n => ‖(R (k n)).vector‖) atTop atTop)
    (hu : Tendsto (fun n => (R (k n)).row.normalizedNorm) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ (R (k n)).index.filter (fun i => (R (k n)).width i ≤ 1/2),
      (R (k n)).width i) atTop (𝓝 0) := by
  have hω : 0 < 2*Real.pi := by positivity
  have hd' : Tendsto (fun n => ‖(R (k n)).vector‖) atTop atTop := hd
  have hg := hd'.eventually (eventually_gt_atTop (max (4*C) 0))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hg
  apply (tendsto_add_atTop_iff_nat n₀).mp
  let j (n : ℕ) := k (n+n₀)
  have hgt (n : ℕ) : max (4*C) 0 < ‖(R (j n)).vector‖ := hn₀ _ (by omega)
  have hpos (n : ℕ) : 0 < ‖(R (j n)).vector‖ := (le_max_right _ _).trans_lt (hgt n)
  have hnvec (n : ℕ) : (R (j n)).scaledVector α ≠ 0 := by
    apply norm_pos_iff.mp
    rw [(R _).norm_scaled hα]
    exact div_pos (hpos n) (mul_pos hα (g _).size_pos)
  let err (n : ℕ) := (2*C) / ‖(R (j n)).vector‖
  have he₀ (n : ℕ) : 0 ≤ err n := div_nonneg (by positivity) (hpos n).le
  have he' (n : ℕ) : err n ≤ 1/2 := by
    apply (div_le_iff₀ (hpos n)).mpr
    linarith [(le_max_left _ _).trans_lt (hgt n)]
  have hj : Tendsto (fun n : ℕ => n+n₀) atTop atTop := tendsto_add_atTop_nat n₀
  have hdn : Tendsto (fun n => ‖(R (j n)).vector‖) atTop atTop := hd'.comp hj
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hdn).const_mul (2*C)
  have hv : Tendsto (fun n => (R (j n)).scaledVector α) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [GridReturns.normalized_eq _ hα]
    simpa using (hu.comp hj).div_const α
  let short (n : ℕ) := (R (j n)).index.filter (fun i => (R (j n)).width i ≤ 1/2)
  have hsub (n : ℕ) : short n ⊆ (R (j n)).index := Finset.filter_subset ..
  let A (n : ℕ) := (R (j n)).packing (short n) (hsub n)
  have hear (n : ℕ) {I : ℝ × ℝ} (hi : I ∈ (A n).tiles) :
      ∃ i ∈ short n, (R (j n)).arc i = I := Finset.mem_image.mp hi
  have hpack := fixed_radial_packing pieces hω hr lip A (fun n => (R (j n)).scaledVector α)
    err hv hnvec he he₀ he' (fun n _ htile => by
      obtain ⟨i, hindex, rfl⟩ := hear n htile
      have hh : (R (j n)).width i ≤ 1/2 := (Finset.mem_filter.mp hindex).2
      dsimp [GridReturns.width] at hh
      nlinarith only [mul_le_mul_of_nonneg_right hh Real.pi_pos.le])
    (fun n _ htile => by
      obtain ⟨i, hindex, rfl⟩ := hear n htile
      exact (R _).relative_chord_error hα (fits _) (hpos n) (hsub n hindex))
  change Tendsto (fun n => ∑ i ∈ short n, (R (j n)).width i) atTop (𝓝 0)
  simpa only [A, GridReturns.packing_mass] using hpack

/-- Endpoint rounding and a common letter-count displacement give both
geometric hypotheses needed for the one-label argument. `cutoff → ∞` is the
only threshold condition needed by this transfer. -/
theorem grid_chordEstimates (g : ℕ → GridWord) {cutoff : ℕ → ℕ}
    (R : (n : ℕ) → GridReturns (g n) (cutoff n))
    (hcut : Tendsto (fun n => (cutoff n : ℝ)) atTop atTop)
    {r : ℝ → ℝ} (pieces : AffinePieces 1 r) (hr : ∀ t ∈ Icc 0 1, 1 ≤ r t)
    {K α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      ‖radial (2*Real.pi) r b - radial (2*Real.pi) r a‖ ≤ K*(b-a))
    (fits : ∀ n, (g n).Fits (radial (2*Real.pi) r) α C) :
    LongReturns.ChordEstimates (fun n => (R n).row) := by
  constructor
  · intro k hk M hM
    have hs : 0 < 2 * α := by positivity
    have hg := (hcut.comp hk).eventually (eventually_gt_atTop ((M+2*C)/(2*α)))
    filter_upwards [hg] with n hbig i hi
    let m := k n
    change i ∈ (R m).index at hi
    change (1:ℝ)/2 ≤ (R m).width i
    by_contra! hshort
    have hl := (R m).short_letters_bound hr hα (fits m) hi hshort.le
    have hlong : (cutoff m : ℝ) ≤ (((R m).last i - (R m).first i : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((R m).long i hi)
    have hlow := mul_le_mul_of_nonneg_left hlong hs.le
    change (M+2*C)/(2*α) < (cutoff m : ℝ) at hbig
    have hlarge := (div_lt_iff₀ hs).mp hbig
    have hd : ‖(R m).vector‖ ≤ M := hM n
    linarith
  · intro k _ hd hu
    exact grid_intermediate_returns g R pieces hr hα hC lip fits k hd hu

/-- The moving threshold used in the manuscript. -/
noncomputable def sqrtCutoff (N : ℕ) : ℕ := ⌈√(N : ℝ)⌉₊

theorem sqrtCutoff_atTop {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (sqrtCutoff (N n) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) <|
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)

theorem sqrtCutoff_fraction {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n) :
    Tendsto (fun n => (sqrtCutoff (N n) : ℝ) / N n) atTop (𝓝 0) := by
  have hN' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hroot := Real.tendsto_sqrt_atTop.comp hN'
  have hupper : Tendsto (fun n => (√(N n : ℝ))⁻¹ + (N n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hroot).add (tendsto_inv_atTop_zero.comp hN')
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall ?_) hupper
  intro n
  have h : (0:ℝ) < N n := Nat.cast_pos.mpr (hpos n)
  have hr := Real.sqrt_pos.mpr h
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N n : ℝ))
  apply ((div_le_div_of_nonneg_right hceil.le h.le).trans_eq ?_)
  field_simp
  nlinarith only [Real.sq_sqrt h.le]

/-- The geometric assumptions of `sample_from_return_forks` are discharged by
concrete disjoint intervals on one common approximating word at each size.
The interval data may depend on the selected node and label. The threshold,
vertex error and curve scale are fixed across *all* such choices. -/
theorem sample_grid_return_forks {Node : ℕ → Type*} [∀ n, Fintype (Node n)]
    {Label : Type*} [Fintype Label] (D : ∀ n, CutTree (Node n))
    (g : ℕ → GridWord) {cutoff : ℕ → ℕ} (hcut : Tendsto (fun n => (cutoff n : ℝ)) atTop atTop)
    {r : ℝ → ℝ} (pieces : AffinePieces 1 r) (hr : ∀ t ∈ Icc 0 1, 1 ≤ r t)
    {K α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      ‖radial (2*Real.pi) r b - radial (2*Real.pi) r a‖ ≤ K*(b-a))
    (fits : ∀ n, (g n).Fits (radial (2*Real.pi) r) α C)
    {T : ℝ} (hT : T < 1) {b μ : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hμ : Tendsto μ atTop (𝓝 0)) (hμpos : ∀ n, 0 ≤ μ n)
    (hleaf : ∀ n x, (D n).Leaf x → (D n).mass x ≤ b n)
    (push : (n : ℕ) → (x : Node n) → Option (LightPush (D n) x Label (μ n)))
    (heasy : ∀ n x, (D n).loss x < T → ¬ (D n).Leaf x → push n x = none →
      ∃ y, (D n).Child x y ∧ (D n).mass x - (D n).mass y ≤ μ n)
    (hgrid : ∀ n x (p : LightPush (D n) x Label (μ n)), push n x = some p →
      ∀ B, ∃ R : GridReturns (g n) (cutoff n), p.returns B = R.row) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, (D n).HasHeavyChild T (ε n)) ∧
      ∃ f : (n : ℕ) → Icc (0 : ℝ) T → Node n,
        (∀ n s t, s ≤ t → (D n).Below (f n s) (f n t)) ∧
        (∀ᶠ n in atTop, ∀ t, t.val ≤ (D n).loss (f n t) ∧ (D n).loss (f n t) ≤ t.val + ε n) ∧
        TendstoUniformly (fun n t => (D n).loss (f n t)) (fun t => t.val) atTop := by
  apply sample_from_return_forks D hT hb hμ hμpos hleaf push heasy
  intro k hk x _ p hp B
  choose R hR using fun m => hgrid _ _ (p m) (hp m) B
  have geom := grid_chordEstimates (fun m => g (k m)) R (hcut.comp hk) pieces hr hα hC lip
    (fun m => fits (k m))
  simpa only [hR] using geom

#print axioms GridWord.chord_error
#print axioms grid_chordEstimates
#print axioms sqrtCutoff_atTop
#print axioms sqrtCutoff_fraction
#print axioms sample_grid_return_forks

end Marsh.ReturnRadial
