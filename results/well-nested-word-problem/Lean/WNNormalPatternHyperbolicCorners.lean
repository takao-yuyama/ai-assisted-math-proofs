import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! A noncollinear joint between two hyperbolic segments strictly increases
length. The complex criterion expresses noncollinearity in the disk chart
that sends the joint to the origin. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open scoped UpperHalfPlane ComplexConjugate

private theorem complex_norm_product_square (x y : ℂ) :
    (x * conj y).re ^ 2 + (x * conj y).im ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
  calc
    _ = ‖x * conj y‖ ^ 2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    _ = _ := by rw [norm_mul,Complex.norm_conj]

private theorem complex_norm_sub_square (x y : ℂ) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * conj y).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem complex_norm_sub_lt {x y : ℂ} (noncollinear : (x * conj y).im ≠ 0) :
    ‖x - y‖ < ‖x‖ + ‖y‖ := by
  have productSquare := complex_norm_product_square x y
  have nonneg : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have lower : -(‖x‖ * ‖y‖) < (x * conj y).re := by
    by_contra! low
    have sq := (sq_le_sq₀ nonneg (show 0 ≤ -(x * conj y).re by linarith)).mpr
      (show ‖x‖ * ‖y‖ ≤ -(x * conj y).re by linarith)
    nlinarith [sq_pos_of_ne_zero noncollinear]
  apply (sq_lt_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  nlinarith [complex_norm_sub_square x y]

private theorem complex_norm_sub_eq_sum {x y : ℂ} (imag : (x * conj y).im = 0)
    (real : (x * conj y).re ≤ 0) : ‖x - y‖ = ‖x‖ + ‖y‖ := by
  have square := complex_norm_product_square x y
  rw [imag,zero_pow (by decide),add_zero] at square
  have prod : -(x * conj y).re = ‖x‖ * ‖y‖ := by
    apply (sq_eq_sq₀ (neg_nonneg.mpr real) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rwa [neg_sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [complex_norm_sub_square]
  nlinarith

private theorem disk_numerator_diff (a b c : ℍ) :
    ((a : ℂ) - b) * ((c : ℂ) - conj (b : ℂ)) -
      ((c : ℂ) - b) * ((a : ℂ) - conj (b : ℂ)) =
      ((a : ℂ) - c) * ((b : ℂ) - conj (b : ℂ)) := by ring

private theorem dist_conj_positive (b : ℍ) : 0 < dist (b : ℂ) (conj (b : ℂ)) := by
  rw [dist_comm,dist_pos,Ne,Complex.conj_eq_iff_im]
  exact b.im_ne_zero

/-- The two directions at the middle point can be tested with the
numerators of their disk coordinates over a common denominator. -/
def NoncollinearAt (a b c : ℍ) : Prop :=
  (((a : ℂ) - b) * ((c : ℂ) - conj (b : ℂ)) *
    conj (((c : ℂ) - b) * ((a : ℂ) - conj (b : ℂ)))).im ≠ 0

/-- If the two directions at the joint are noncollinear, taking the direct
segment is strictly shorter. -/
theorem dist_lt_dist_add_of_noncollinear (a b c : ℍ)
    (turn : NoncollinearAt a b c) :
    dist a c < dist a b + dist b c := by
  unfold NoncollinearAt at turn
  have strict := complex_norm_sub_lt turn
  rw [disk_numerator_diff] at strict
  simp only [norm_mul,← Complex.dist_eq] at strict
  rw [← div_lt_div_iff_of_pos_right (zero_lt_two' ℝ),← Real.sinh_lt_sinh,
    UpperHalfPlane.sinh_half_dist a c,UpperHalfPlane.sinh_half_dist_add_dist,
    div_mul_eq_div_div _ _ (dist (b : ℂ) (conj (b : ℂ))),lt_div_iff₀ (dist_conj_positive b),
    div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * Real.sqrt (a.im * c.im))]
  simpa only [dist_comm (c : ℂ) (b : ℂ),mul_comm (dist (b : ℂ) (c : ℂ))] using strict

/-- Opposite directions in the disk centered at the middle point
give equality in the hyperbolic triangle inequality. -/
theorem dist_eq_dist_add_of_opposite_directions (a b c : ℍ)
    (imag : (((a : ℂ) - b) * ((c : ℂ) - conj (b : ℂ)) *
      conj (((c : ℂ) - b) * ((a : ℂ) - conj (b : ℂ)))).im = 0)
    (real : (((a : ℂ) - b) * ((c : ℂ) - conj (b : ℂ)) *
      conj (((c : ℂ) - b) * ((a : ℂ) - conj (b : ℂ)))).re ≤ 0) :
    dist a c = dist a b + dist b c := by
  have eq := complex_norm_sub_eq_sum imag real
  rw [disk_numerator_diff] at eq
  simp only [norm_mul,← Complex.dist_eq] at eq
  rw [UpperHalfPlane.dist_eq_iff_eq_sinh,UpperHalfPlane.sinh_half_dist_add_dist,
    div_mul_eq_div_div _ _ (dist (b : ℂ) (conj (b : ℂ))),eq_div_iff (dist_conj_positive b).ne',
    div_mul_eq_mul_div,
    div_left_inj' (by positivity : (2 : ℝ) * Real.sqrt (a.im * c.im) ≠ 0)]
  simpa only [dist_comm (c : ℂ) (b : ℂ),mul_comm (dist (b : ℂ) (c : ℂ))] using eq

/-- If two geodesic segments pass through the same point, exchanging
their endpoints strictly reduces their total length whenever one of
the new paths bends there. -/
theorem dist_sum_lt_of_repairing (a a' b b' z : ℍ)
    (first : dist a a' = dist a z + dist z a') (second : dist b b' = dist b z + dist z b')
    (turn : NoncollinearAt a z b') :
    dist a b' + dist b a' < dist a a' + dist b b' := by
  have shorter := dist_lt_dist_add_of_noncollinear a z b' turn
  have remaining := dist_triangle b z a'
  linarith only [first,second,shorter,remaining]

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
