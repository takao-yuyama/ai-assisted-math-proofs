import WNNormalPatternIdealProjective
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Arclength on the affine parameter of a projective hyperbolic chord. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

noncomputable section

theorem coordinates_injective : Function.Injective coordinates := by
  intro x y same
  have between : coordinates y = blend 0 (coordinates x) (coordinates x) := by
    simpa [blend] using same.symm
  have add := dist_eq_add_dist_of_blend x y x (by norm_num) between
  rw [dist_self, dist_comm y x] at add
  exact dist_eq_zero.mp (by linarith)

variable {a b : ℍ} (ha : InTriangle (coordinates a)) (hb : InTriangle (coordinates b))

/-- Convert an affine chord parameter to its hyperbolic point. -/
def chordPoint (t : unitInterval) : ℍ :=
  let p := blend (t : ℝ) (coordinates a) (coordinates b)
  let hp : InTriangle p := blend_mem ha hb t.property
  point p hp.finite hp.quadratic_pos

theorem coordinates_chordPoint (t : unitInterval) :
    coordinates (chordPoint ha hb t) = blend (t : ℝ) (coordinates a) (coordinates b) := by
  have hp := blend_mem ha hb t.property
  exact coordinates_point _ hp.finite hp.quadratic_pos hp.unit

@[simp] theorem chordPoint_zero : chordPoint ha hb 0 = a :=
  coordinates_injective (by simpa [blend] using coordinates_chordPoint ha hb 0)

@[simp] theorem chordPoint_one : chordPoint ha hb 1 = b :=
  coordinates_injective (by simpa [blend] using coordinates_chordPoint ha hb 1)

theorem continuous_chordPoint : Continuous (chordPoint ha hb) := by
  let p (t : unitInterval) := blend (t : ℝ) (coordinates a) (coordinates b)
  have cp : Continuous p := by
    unfold p blend
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have finite (t : unitInterval) : (p t).1 + (p t).2.1 ≠ 0 :=
    (blend_mem ha hb t.property).finite.ne'
  have cden : Continuous (fun t => (p t).1 + (p t).2.1) := cp.fst.add cp.snd.fst
  have cre : Continuous (fun t => (p t).2.1 / ((p t).1 + (p t).2.1)) := cp.snd.fst.div cden finite
  have cquad : Continuous (fun t => quadratic (p t)) := by
    unfold quadratic
    exact (cp.fst.mul cp.snd.fst).add (cden.mul cp.snd.snd)
  have cim : Continuous (fun t => Real.sqrt (quadratic (p t)) / ((p t).1 + (p t).2.1)) :=
    (Real.continuous_sqrt.comp cquad).div cden finite
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have c := (Complex.continuous_ofReal.comp cre).add
    ((Complex.continuous_ofReal.comp cim).mul (continuous_const (y := Complex.I)))
  convert c using 1
  funext t
  apply Complex.ext <;>
    simp only [chordPoint, point, p, Function.comp_apply, Pi.add_apply, Pi.mul_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

theorem chordPoint_injective (different : a ≠ b) : Function.Injective (chordPoint ha hb) := by
  intro s t equal
  have coords := congrArg coordinates equal
  rw [coordinates_chordPoint, coordinates_chordPoint] at coords
  apply Subtype.ext
  have distinct : coordinates a ≠ coordinates b := fun eq => different (coordinates_injective eq)
  apply AffineMap.lineMap_injective ℝ distinct
  simpa only [AffineMap.lineMap_apply_module, blend] using coords

/-- Distance from the initial endpoint as a function of the affine
parameter. -/
def chordCoordinate (t : unitInterval) : ℝ := dist a (chordPoint ha hb t)

theorem continuous_chordCoordinate : Continuous (chordCoordinate ha hb) :=
  continuous_const.dist (continuous_chordPoint ha hb)

@[simp] theorem chordCoordinate_zero : chordCoordinate ha hb 0 = 0 := by
  simp [chordCoordinate]

@[simp] theorem chordCoordinate_one : chordCoordinate ha hb 1 = dist a b := by
  simp [chordCoordinate]

private theorem blend_blend_left (r t : ℝ) (x y : Coordinates) :
    blend r x (blend t x y) = blend (r * t) x y := by
  unfold blend
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  rw [show (1 - r) + r * (1 - t) = 1 - r * t by ring]

/-- The affine ordering of subarc endpoints agrees with hyperbolic
arclength. -/
theorem chordCoordinate_sub (s t : unitInterval) (ordered : s ≤ t) :
    chordCoordinate ha hb t - chordCoordinate ha hb s =
      dist (chordPoint ha hb s) (chordPoint ha hb t) := by
  rcases eq_or_lt_of_le ordered with rfl | order
  · simp
  have less : (s : ℝ) < (t : ℝ) := order
  have positive : 0 < (t : ℝ) := s.property.1.trans_lt less
  let r : ℝ := (s : ℝ) / (t : ℝ)
  have within : r ∈ Icc 0 1 :=
    ⟨div_nonneg s.property.1 positive.le, (div_le_one positive).mpr less.le⟩
  have between : coordinates (chordPoint ha hb s) =
      blend r (coordinates a) (coordinates (chordPoint ha hb t)) := by
    rw [coordinates_chordPoint, coordinates_chordPoint, blend_blend_left,
      show r * (t : ℝ) = (s : ℝ) from div_mul_cancel₀ _ positive.ne']
  have add := dist_eq_add_dist_of_blend a (chordPoint ha hb s) (chordPoint ha hb t) within between
  change dist a (chordPoint ha hb t) - dist a (chordPoint ha hb s) = _
  linarith

theorem strictMono_chordCoordinate (different : a ≠ b) : StrictMono (chordCoordinate ha hb) := by
  intro s t order
  have separate : chordPoint ha hb s ≠ chordPoint ha hb t :=
    fun eq => order.ne (chordPoint_injective ha hb different eq)
  have positive := dist_pos.mpr separate
  linarith only [chordCoordinate_sub ha hb s t order.le, positive]

theorem range_chordCoordinate (different : a ≠ b) :
    range (chordCoordinate ha hb) = Icc 0 (dist a b) := by
  have mono := (strictMono_chordCoordinate ha hb different).monotone
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨by simpa using mono (show 0 ≤ t from t.property.1),
           by simpa using mono (show t ≤ 1 from t.property.2)⟩
  · intro z hz
    have connected := (isPreconnected_range (continuous_chordCoordinate ha hb)).ordConnected
    have initial : (0 : ℝ) ∈ range (chordCoordinate ha hb) := ⟨0, chordCoordinate_zero ha hb⟩
    have final : dist a b ∈ range (chordCoordinate ha hb) := ⟨1, chordCoordinate_one ha hb⟩
    exact connected.out initial final hz

private theorem chordCoordinate_measurableEmbedding (different : a ≠ b) :
    MeasurableEmbedding (chordCoordinate ha hb) :=
  ((continuous_chordCoordinate ha hb).isClosedEmbedding
    (strictMono_chordCoordinate ha hb different).injective).measurableEmbedding

/-- Pull Lebesgue measure in arclength coordinates back to the affine
parameter of the nonconstant chord. -/
def chordLengthMeasure (_different : a ≠ b) : Measure unitInterval :=
  Measure.comap (chordCoordinate ha hb) volume

theorem chordLengthMeasure_univ (different : a ≠ b) :
    chordLengthMeasure ha hb different univ = ENNReal.ofReal (dist a b) := by
  rw [chordLengthMeasure, (chordCoordinate_measurableEmbedding ha hb different).comap_apply,
    image_univ, range_chordCoordinate ha hb different, Real.volume_Icc, sub_zero]

theorem chordLengthMeasure_Icc (different : a ≠ b) {s t : unitInterval} (ordered : s ≤ t) :
    chordLengthMeasure ha hb different (Icc s t) =
      ENNReal.ofReal (dist (chordPoint ha hb s) (chordPoint ha hb t)) := by
  let d := chordCoordinate ha hb
  have strict : StrictMono d := strictMono_chordCoordinate ha hb different
  have image : d '' Icc s t = Icc (d s) (d t) := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨strict.monotone hx.1, strict.monotone hx.2⟩
    · intro z hz
      have includes : z ∈ Icc 0 (dist a b) := by
        have hs : 0 ≤ d s := by simpa [d] using strict.monotone (show 0 ≤ s from s.property.1)
        have ht : d t ≤ dist a b := by simpa [d] using strict.monotone (show t ≤ 1 from t.property.2)
        exact ⟨hs.trans hz.1, hz.2.trans ht⟩
      obtain ⟨x, rfl⟩ : z ∈ range d := (range_chordCoordinate ha hb different).symm ▸ includes
      exact ⟨x, ⟨strict.le_iff_le.mp hz.1, strict.le_iff_le.mp hz.2⟩, rfl⟩
  rw [chordLengthMeasure, (chordCoordinate_measurableEmbedding ha hb different).comap_apply,
    show chordCoordinate ha hb '' Icc s t = Icc (d s) (d t) from image, Real.volume_Icc]
  exact congrArg ENNReal.ofReal (chordCoordinate_sub ha hb s t ordered)

theorem chordLengthMeasure_singleton (different : a ≠ b) (s : unitInterval) :
    chordLengthMeasure ha hb different {s} = 0 := by
  rw [chordLengthMeasure, (chordCoordinate_measurableEmbedding ha hb different).comap_apply,
    image_singleton, measure_singleton]

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
