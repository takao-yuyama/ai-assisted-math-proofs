import WNNormalPatternIdealProjective
import WNNormalPatternIdealSymmetry
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! First variation along a directed side of the ideal triangle.
The derivative strictly decreases as the opposite endpoint moves
through the other two sides from the first corner to the last. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Set
open scoped UpperHalfPlane

noncomputable section

def verticalExp (s : ℝ) : ℍ := ⟨⟨0,Real.exp s⟩,Real.exp_pos s⟩

private def verticalCosh (z : ℍ) (s : ℝ) : ℝ :=
  (Real.exp s + (z.re ^ 2 + z.im ^ 2) * Real.exp (-s)) / (2 * z.im)

private theorem verticalCosh_eq (z : ℍ) (s : ℝ) :
    Real.cosh (dist (verticalExp s) z) = verticalCosh z s := by
  rw [UpperHalfPlane.cosh_dist']
  change ((0 - z.re) ^ 2 + Real.exp s ^ 2 + z.im ^ 2) / (2 * Real.exp s * z.im) = _
  rw [verticalCosh,Real.exp_neg]
  field_simp [(Real.exp_pos s).ne',z.im_pos.ne']
  ring

private theorem hasDerivAt_verticalCosh (z : ℍ) (s : ℝ) :
    HasDerivAt (verticalCosh z)
      ((Real.exp s - (z.re ^ 2 + z.im ^ 2) * Real.exp (-s)) / (2 * z.im)) s := by
  have opposite := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have variation := ((Real.hasDerivAt_exp s).add (opposite.const_mul (z.re ^ 2 + z.im ^ 2))).div_const (2*z.im)
  change HasDerivAt (fun t => (Real.exp t + (z.re ^ 2 + z.im ^ 2) * Real.exp (-t)) / (2 * z.im)) _ _
  simpa [Function.comp_def,sub_eq_add_neg] using variation

theorem hasDerivAt_dist_verticalExp (s : ℝ) {z : ℍ} (hz : z.re ≠ 0) :
    HasDerivAt (fun t => dist (verticalExp t) z)
      ((Real.exp s - (z.re ^ 2 + z.im ^ 2) * Real.exp (-s)) /
        (2 * z.im * Real.sinh (dist (verticalExp s) z))) s := by
  have distance : 0 < dist (verticalExp s) z := dist_pos.mpr (fun e => hz ((congrArg UpperHalfPlane.re e).symm))
  have above : verticalCosh z s ∈ Ioi (1 : ℝ) := by
    rw [← verticalCosh_eq]
    exact Real.one_lt_cosh.mpr distance.ne'
  have asDist : (Real.arcosh ∘ verticalCosh z) = fun t => dist (verticalExp t) z := by
    funext t
    exact (congrArg Real.arcosh (verticalCosh_eq z t)).symm.trans (Real.arcosh_cosh dist_nonneg)
  have square := Real.sinh_arcosh above.le
  rw [show Real.arcosh (verticalCosh z s) = _ from congrFun asDist s] at square
  have chain := (Real.hasDerivAt_arcosh above).comp s (hasDerivAt_verticalCosh z s)
  rw [asDist,← square] at chain
  convert chain using 1
  field_simp [(Real.sinh_pos_iff.mpr distance).ne',z.im_pos.ne']

/-- The horizontal coordinate of the centre of the joining geodesic,
after scaling the start point on the vertical side to height one. -/
def verticalSlope (s : ℝ) (z : ℍ) : ℝ :=
  (z.re ^ 2 + z.im ^ 2 - (Real.exp s) ^ 2) / (2 * Real.exp s * z.re)

private theorem sinh_dist_verticalExp (s : ℝ) {z : ℍ} (hz : 0 < z.re) :
    Real.sinh (dist (verticalExp s) z) = z.re / z.im * √(1 + verticalSlope s z ^ 2) := by
  have ht := Real.exp_pos s
  have cosh_eq : Real.cosh (dist (verticalExp s) z) =
      ((Real.exp s) ^ 2 + (z.re ^ 2 + z.im ^ 2)) / (2 * Real.exp s * z.im) := by
    rw [UpperHalfPlane.cosh_dist']
    change ((0 - z.re) ^ 2 + Real.exp s ^ 2 + z.im ^ 2) / (2 * Real.exp s * z.im) = _
    ring
  have identity := Real.cosh_sq_sub_sinh_sq (dist (verticalExp s) z)
  rw [cosh_eq] at identity
  have squared : (Real.sinh (dist (verticalExp s) z)) ^ 2 =
      (z.re / z.im) ^ 2 * (1 + verticalSlope s z ^ 2) := by
    calc
      _ = (((Real.exp s) ^ 2 + (z.re ^ 2 + z.im ^ 2)) / (2 * Real.exp s * z.im)) ^ 2 - 1 := by
        linarith only [identity]
      _ = _ := by
        unfold verticalSlope
        field_simp [ht.ne',hz.ne',z.im_pos.ne']
        ring
  apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr dist_nonneg) (by positivity)).mp
  rw [squared,mul_pow,Real.sq_sqrt (by positivity)]

/-- First variation at the axis of the open chord, as an increasing
angle on the other side of the axis gives a smaller derivative. -/
theorem hasDerivAt_dist_verticalExp_of_re_pos (s : ℝ) {z : ℍ} (hz : 0 < z.re) :
    HasDerivAt (fun t => dist (verticalExp t) z)
      (-Real.tanh (Real.arsinh (verticalSlope s z))) s := by
  have hsqrt : 0 < √(1 + verticalSlope s z ^ 2) := Real.sqrt_pos.2 (by positivity)
  convert hasDerivAt_dist_verticalExp s hz.ne' using 1
  rw [Real.tanh_arsinh,sinh_dist_verticalExp s hz,Real.exp_neg,verticalSlope]
  field_simp [(Real.exp_pos s).ne',hz.ne',z.im_pos.ne',hsqrt.ne']
  ring

private theorem vertical_deriv_lt_of_slope_lt (s : ℝ) {z w : ℍ}
    (hz : 0 < z.re) (hw : 0 < w.re) (order : verticalSlope s z < verticalSlope s w) :
    deriv (fun t => dist (verticalExp t) w) s < deriv (fun t => dist (verticalExp t) z) s := by
  rw [(hasDerivAt_dist_verticalExp_of_re_pos s hz).deriv,(hasDerivAt_dist_verticalExp_of_re_pos s hw).deriv]
  apply neg_lt_neg
  apply (Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
    ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).mp
  rw [Real.artanh_tanh,Real.artanh_tanh]
  exact Real.arsinh_strictMono order

theorem verticalExp_sideCoordinate (t : Ioo (0 : ℝ) 1) :
    verticalExp (sideCoordinate t) = (Side.vertical false).point t := by
  apply UpperHalfPlane.ext_iff.mpr
  apply Complex.ext
  · rfl
  · change Real.exp (Real.log (t.val / (1 - t.val))) = t.val / (1 - t.val)
    rw [Real.exp_log (div_pos t.property.1 (sub_pos.mpr t.property.2))]

private theorem semicircle_norm_sq (t : Ioo (0 : ℝ) 1) :
    (Side.semicircle.point t).re ^ 2 + (Side.semicircle.point t).im ^ 2 =
      (Side.semicircle.point t).re := by
  let d := t.val ^ 2 + (1 - t.val) ^ 2
  have nonzero : d ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos t.property.1) (sq_nonneg _)).ne'
  change (t.val ^ 2 / d) ^ 2 + (t.val * (1 - t.val) / d) ^ 2 = t.val ^ 2 / d
  field_simp [nonzero]
  unfold d
  ring

private theorem slope_semicircle (s : ℝ) (t : Ioo (0 : ℝ) 1) :
    verticalSlope s (Side.semicircle.point t) =
      (1 - (Real.exp s)^2 / Projective.sideParameter t.val) / (2 * Real.exp s) := by
  have re_eq : (Side.semicircle.point t).re = Projective.sideParameter t.val := rfl
  rw [verticalSlope,semicircle_norm_sq,re_eq]
  field_simp [(Projective.sideParameter_mem t.property).1.ne',(Real.exp_pos s).ne']

private theorem slope_right_vertical (s : ℝ) (t : Ioo (0 : ℝ) 1) :
    verticalSlope s ((Side.vertical true).point t) =
      (1 + (t.val / (1-t.val)) ^ 2 - (Real.exp s)^2) / (2 * Real.exp s) := by
  change (1 ^ 2 + (t.val / (1-t.val)) ^ 2 - (Real.exp s)^2) / (2 * Real.exp s * 1) = _
  rw [one_pow,mul_one]

/-- Moving the other endpoint along the semicircle from zero to one
strictly decreases the first variation along the common vertical side. -/
theorem vertical_deriv_semicircle_strictAnti (s : ℝ) :
    StrictAnti (fun t : Ioo (0 : ℝ) 1 => deriv (fun r => dist (verticalExp r) (Side.semicircle.point t)) s) := by
  intro t u order
  have pointT := Projective.sideParameter_mem t.property
  have pointU := Projective.sideParameter_mem u.property
  have param := Projective.sideParameter_strictMonoOn t.property u.property order
  apply vertical_deriv_lt_of_slope_lt s (z := Side.semicircle.point t) (w := Side.semicircle.point u)
    pointT.1 pointU.1
  rw [slope_semicircle,slope_semicircle]
  apply div_lt_div_of_pos_right _ (mul_pos two_pos (Real.exp_pos s))
  apply sub_lt_sub_left
  exact (div_lt_div_iff₀ pointU.1 pointT.1).mpr (mul_lt_mul_of_pos_left param (sq_pos_of_pos (Real.exp_pos s)))

/-- The same first variation strictly decreases on the remaining side
from one to infinity. -/
theorem vertical_deriv_right_vertical_strictAnti (s : ℝ) :
    StrictAnti (fun t : Ioo (0 : ℝ) 1 => deriv
      (fun r => dist (verticalExp r) ((Side.vertical true).point t)) s) := by
  intro t u order
  have re (x : Ioo (0 : ℝ) 1) : 0 < ((Side.vertical true).point x).re := one_pos
  apply vertical_deriv_lt_of_slope_lt s (re t) (re u)
  rw [slope_right_vertical,slope_right_vertical]
  have ltY : t.val / (1 - t.val) < u.val / (1 - u.val) := by
    have tu : t.val < u.val := order
    apply (div_lt_div_iff₀ (sub_pos.mpr t.property.2) (sub_pos.mpr u.property.2)).mpr
    nlinarith only [tu]
  have ltY2 := (sq_lt_sq₀ (div_pos t.property.1 (sub_pos.mpr t.property.2)).le
    (div_pos u.property.1 (sub_pos.mpr u.property.2)).le).mpr ltY
  apply div_lt_div_of_pos_right _ (mul_pos two_pos (Real.exp_pos s))
  linarith only [ltY2]

theorem vertical_deriv_lt_from_other_side (s : ℝ) (t u : Ioo (0 : ℝ) 1) :
    deriv (fun r => dist (verticalExp r) ((Side.vertical true).point u)) s <
      deriv (fun r => dist (verticalExp r) (Side.semicircle.point t)) s := by
  have x := Projective.sideParameter_mem t.property
  apply vertical_deriv_lt_of_slope_lt s (z := Side.semicircle.point t) (w := (Side.vertical true).point u)
    x.1 one_pos
  rw [slope_semicircle,slope_right_vertical]
  have e := Real.exp_pos s
  have lower : (Real.exp s)^2 < (Real.exp s)^2 / Projective.sideParameter t.val := by
    apply (lt_div_iff₀ x.1).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left x.2 (sq_pos_of_pos e)
  have upper : 0 < (u.val / (1 - u.val)) ^ 2 := sq_pos_of_pos (div_pos u.property.1 (sub_pos.mpr u.property.2))
  apply div_lt_div_of_pos_right _ (mul_pos two_pos e)
  linarith only [lower,upper]

/-- The point of the open edge at signed arclength `s` from its midpoint. -/
def positionAtArclength (s : ℝ) : Ioo (0 : ℝ) 1 :=
  ⟨Real.exp s / (1 + Real.exp s),by
    have exp := Real.exp_pos s
    exact ⟨div_pos exp (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩⟩

@[simp] theorem sideCoordinate_positionAtArclength (s : ℝ) :
    sideCoordinate (positionAtArclength s) = s := by
  have hp : 0 < 1 + Real.exp s := by positivity
  have rest : 1 - Real.exp s / (1 + Real.exp s) = 1 / (1 + Real.exp s) := by
    field_simp [hp.ne']
    ring
  change Real.log ((Real.exp s / (1+Real.exp s)) / (1-Real.exp s / (1+Real.exp s))) = s
  rw [rest,div_div_eq_mul_div,div_one]
  have cancel : Real.exp s / (1 + Real.exp s) * (1 + Real.exp s) = Real.exp s := by field_simp [hp.ne']
  rw [cancel,Real.log_exp]

@[simp] theorem positionAtArclength_sideCoordinate (t : Ioo (0 : ℝ) 1) :
    positionAtArclength (sideCoordinate t) = t := by
  apply Subtype.ext
  change Real.exp (sideCoordinate t) / (1 + Real.exp (sideCoordinate t)) = t.val
  have rest := sub_pos.mpr t.property.2
  rw [sideCoordinate,Real.exp_log (div_pos t.property.1 rest)]
  have hp : 0 < 1 + t.val / (1-t.val) := add_pos_of_pos_of_nonneg one_pos (div_pos t.property.1 rest).le
  field_simp [hp.ne',rest.ne']
  ring

def movingChordLength {u v : Corner} (uv : u ≠ v) (z : ℍ) (s : ℝ) : ℝ :=
  dist ((DirectedSide.between u v uv).point (positionAtArclength s)) z

/-- The arc length is differentiable as its first endpoint moves along
the common side. Its derivative strictly decreases with the second
endpoint along the two remaining sides, in order from `u` to `v`. -/
theorem directed_firstVariation {u v w : Corner} (uv : u ≠ v) (uw : u ≠ w) (wv : w ≠ v) (s : ℝ) :
    let left (t : Ioo (0 : ℝ) 1) := movingChordLength uv ((DirectedSide.between u w uw).point t)
    let right (t : Ioo (0 : ℝ) 1) := movingChordLength uv ((DirectedSide.between w v wv).point t)
    (∀ t, DifferentiableAt ℝ (left t) s) ∧ (∀ t, DifferentiableAt ℝ (right t) s) ∧
      StrictAnti (fun t => deriv (left t) s) ∧ StrictAnti (fun t => deriv (right t) s) ∧
      ∀ t q, deriv (right q) s < deriv (left t) s := by
  dsimp only
  obtain ⟨F,isom,axis,left,right⟩ := exists_idealTriangle_normalization uv uw wv
  have normalize (z : ℍ) : movingChordLength uv z = fun r => dist (verticalExp r) (F z) := by
    funext r
    unfold movingChordLength
    rw [← isom.dist_eq ((DirectedSide.between u v uv).point (positionAtArclength r)) z,axis,
      ← verticalExp_sideCoordinate,sideCoordinate_positionAtArclength]
  have left_formula (t : Ioo (0 : ℝ) 1) :
      movingChordLength uv ((DirectedSide.between u w uw).point t) =
        fun r => dist (verticalExp r) (Side.semicircle.point t) := by rw [normalize,left]
  have right_formula (t : Ioo (0 : ℝ) 1) :
      movingChordLength uv ((DirectedSide.between w v wv).point t) =
        fun r => dist (verticalExp r) ((Side.vertical true).point t) := by rw [normalize,right]
  simp only [left_formula,right_formula]
  refine ⟨?_,?_,vertical_deriv_semicircle_strictAnti s,vertical_deriv_right_vertical_strictAnti s,
    vertical_deriv_lt_from_other_side s⟩
  · intro t
    have hx : 0 < (Side.semicircle.point t).re := (Projective.sideParameter_mem t.property).1
    exact (hasDerivAt_dist_verticalExp_of_re_pos s hx).differentiableAt
  · intro t
    have hx : 0 < ((Side.vertical true).point t).re := one_pos
    exact (hasDerivAt_dist_verticalExp_of_re_pos s hx).differentiableAt

end
end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.hasDerivAt_dist_verticalExp_of_re_pos
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.vertical_deriv_semicircle_strictAnti
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.vertical_deriv_right_vertical_strictAnti
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.vertical_deriv_lt_from_other_side
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.directed_firstVariation
