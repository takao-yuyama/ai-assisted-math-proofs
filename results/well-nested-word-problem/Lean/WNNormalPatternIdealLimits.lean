import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! Boundary limits of endpoints at bounded hyperbolic distance, at a
finite real boundary point and in the chart of increasing imaginary part. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealLimits

open Filter
open scoped Topology UpperHalfPlane

variable {ι : Type*} {l : Filter ι} {z w : ι → ℍ} {r : ℝ}

/-- At bounded hyperbolic distance, convergence to a finite ideal point
of the upper half-plane transfers to the other endpoint. -/
theorem tendsto_real_boundary_of_dist_le {a : ℂ} (boundary : a.im = 0)
    (near : Tendsto (fun i => (z i : ℂ)) l (𝓝 a))
    (bounded : ∀ᶠ i in l, dist (z i) (w i) ≤ r) :
    Tendsto (fun i => (w i : ℂ)) l (𝓝 a) := by
  have imag : Tendsto (fun i => (z i).im) l (𝓝 0) := by
    simpa only [boundary, Function.comp_def, UpperHalfPlane.coe_im] using
      Complex.continuous_im.continuousAt.tendsto.comp near
  have bound : ∀ᶠ i in l, dist (w i : ℂ) (z i : ℂ) ≤ (z i).im * (Real.exp r - 1) := by
    filter_upwards [bounded] with i hi
    exact (UpperHalfPlane.dist_coe_le (w i) (z i)).trans
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr (dist_comm (w i) (z i) ▸ hi)) 1) (z i).im_pos.le)
  have scaled : Tendsto (fun i => (z i).im * (Real.exp r - 1)) l (𝓝 0) := by
    simpa only [zero_mul] using imag.mul (tendsto_const_nhds (x := Real.exp r - 1))
  have zero : Tendsto (fun i => dist (w i : ℂ) (z i : ℂ)) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) bound scaled
  have limit := zero.add (tendsto_iff_dist_tendsto_zero.mp near)
  rw [zero_add] at limit
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun i => dist_triangle (w i : ℂ) (z i : ℂ) a) limit)

/-- In the chart where an ideal corner is infinity, divergence of the
height transfers across a bounded hyperbolic arc. -/
theorem tendsto_im_atTop_of_dist_le (escape : Tendsto (fun i => (z i).im) l atTop)
    (bounded : ∀ᶠ i in l, dist (z i) (w i) ≤ r) :
    Tendsto (fun i => (w i).im) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(tendsto_atTop.mp escape) (b * Real.exp r), bounded] with i hi radius
  have scale : (z i).im ≤ (w i).im * Real.exp r :=
    (UpperHalfPlane.im_le_im_mul_exp_dist (z i) (w i)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr radius) (w i).im_pos.le)
  exact (mul_le_mul_iff_of_pos_right (Real.exp_pos r)).mp (hi.trans scale)

end WellNestedWordProblem.Geometry.NormalPattern.IdealLimits
