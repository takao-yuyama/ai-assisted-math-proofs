import WellNestedWordProblem.AnnulusSplitting.ClippedCorner
import Mathlib.Analysis.Calculus.DSlope

/-! The first-order length of a small corner in the upper half-plane
is its Euclidean velocity triangle, scaled by the inverse height. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Filter Set
open scoped UpperHalfPlane Topology

noncomputable section

set_option maxHeartbeats 950000 in
/-- Hyperbolic distance between two differentiable paths with the same
origin has a right first-order term given by their relative velocity. -/
theorem tendsto_hyperbolic_dist_div_of_common_origin
    {x y : ℝ → ℍ} {p : ℍ} {u v : ℂ}
    (atX : x 0 = p) (atY : y 0 = p)
    (dx : HasDerivAt (fun t => (x t : ℂ)) u 0)
    (dy : HasDerivAt (fun t => (y t : ℂ)) v 0) :
    Tendsto (fun t => dist (x t) (y t) / t) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (‖u - v‖ / p.im)) := by
  let left := 𝓝[Set.Ioi (0 : ℝ)] 0
  have slopeLimit : Tendsto (fun t => dist (x t : ℂ) (y t : ℂ) / t) left (𝓝 ‖u - v‖) := by
    apply (dx.sub dy).tendsto_slope_zero_right.norm.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
    have positive : 0 < t := ht
    simp only [zero_add, Pi.sub_apply, atX, atY, sub_self, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr positive), dist_eq_norm, div_eq_mul_inv, mul_comm]
  have xLimit : Tendsto (fun t => (x t : ℂ)) left (𝓝 (p : ℂ)) := by
    simpa only [atX] using dx.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have yLimit : Tendsto (fun t => (y t : ℂ)) left (𝓝 (p : ℂ)) := by
    simpa only [atY] using dy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  let scale (t : ℝ) := 2 * Real.sqrt ((x t).im * (y t).im)
  have imX : Tendsto (fun t => (x t).im) left (𝓝 p.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp xLimit
  have imY : Tendsto (fun t => (y t).im) left (𝓝 p.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp yLimit
  have denom : Tendsto scale left (𝓝 (2 * p.im)) := by
    have sqrtLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (imX.mul imY)
    simpa only [scale, Function.comp_apply, Real.sqrt_mul_self p.im_pos.le] using tendsto_const_nhds.mul sqrtLimit
  have nonzero : (2 : ℝ) * p.im ≠ 0 := mul_ne_zero two_ne_zero p.im_pos.ne'
  let d (t : ℝ) := dist (x t : ℂ) (y t : ℂ) / scale t
  have dZero : Tendsto d left (𝓝 0) := by
    change Tendsto ((fun t => dist (x t : ℂ) (y t : ℂ)) / scale) left (𝓝 0)
    simpa only [dist_self, zero_div] using (xLimit.dist yLimit).div denom nonzero
  have arsinhSlope : Tendsto (dslope Real.arsinh 0) (𝓝 0) (𝓝 1) := by
    have derivative : HasDerivAt Real.arsinh 1 0 := by simpa using Real.hasDerivAt_arsinh 0
    have continuous := continuousAt_dslope_same.mpr derivative.differentiableAt
    simpa only [dslope_same, derivative.deriv] using continuous.tendsto
  have scaled := ((tendsto_const_nhds (x := (2 : ℝ))).mul (arsinhSlope.comp dZero)).mul
    (slopeLimit.div denom nonzero)
  have limit : 2 * 1 * (‖u - v‖ / (2 * p.im)) = ‖u - v‖ / p.im := by ring
  rw [limit] at scaled
  apply scaled.congr'
  filter_upwards with t
  have slopeFormula : d t * dslope Real.arsinh 0 (d t) = Real.arsinh (d t) := by
    simpa only [sub_zero, smul_eq_mul, Real.arsinh_zero] using sub_smul_dslope Real.arsinh 0 (d t)
  change 2 * dslope Real.arsinh 0 (d t) * ((dist (x t : ℂ) (y t : ℂ) / t) / scale t) =
    dist (x t) (y t) / t
  rw [UpperHalfPlane.dist_eq]
  change _ = 2 * Real.arsinh (d t) / t
  rw [← slopeFormula]
  unfold d
  ring

set_option maxHeartbeats 1100000 in
/-- If the three velocities have a strict Euclidean triangle defect,
the two adjacent lengths and the hyperbolic defect all dominate any
stationary cost variation at sufficiently small positive times. -/
theorem eventually_corner_saving_gt_stationary_cost_of_velocities
    {x y z : ℝ → ℍ} {p : ℍ} {u v w : ℂ}
    (atX : x 0 = p) (atY : y 0 = p) (atZ : z 0 = p)
    (dx : HasDerivAt (fun t => (x t : ℂ)) u 0) (dy : HasDerivAt (fun t => (y t : ℂ)) v 0)
    (dz : HasDerivAt (fun t => (z t : ℂ)) w 0)
    (turn : ‖u - w‖ < ‖u - v‖ + ‖v - w‖)
    {cost : ℝ → ℝ} (stationary : HasDerivAt cost 0 0) :
    ∃ σ > 0, ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      cost t - cost 0 + σ * t <
        min (dist (x t) (y t)) (min (dist (y t) (z t))
          (dist (x t) (y t) + dist (y t) (z t) - dist (x t) (z t))) := by
  let limitLeft := ‖u - v‖ / p.im
  let limitRight := ‖v - w‖ / p.im
  let limitDefect := limitLeft + limitRight - ‖u - w‖ / p.im
  let bound := min limitLeft (min limitRight limitDefect)
  let σ := bound / 3
  have uv : u ≠ v := by
    intro eq
    rw [eq, sub_self, norm_zero, zero_add] at turn
    exact (lt_irrefl _) turn
  have vw : v ≠ w := by
    intro eq
    rw [eq, sub_self, norm_zero, add_zero] at turn
    exact (lt_irrefl _) turn
  have leftPos : 0 < limitLeft := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr uv)) p.im_pos
  have rightPos : 0 < limitRight := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr vw)) p.im_pos
  have defectPos : 0 < limitDefect := by
    dsimp [limitDefect, limitLeft, limitRight]
    rw [← add_div, ← sub_div]
    exact div_pos (sub_pos.mpr turn) p.im_pos
  have boundPos : 0 < bound := lt_min leftPos (lt_min rightPos defectPos)
  have σpos : 0 < σ := div_pos boundPos (by norm_num)
  have smaller {d : ℝ} (lower : bound ≤ d) : 2 * σ < d := by
    dsimp only [σ]
    linarith
  have limitXY := tendsto_hyperbolic_dist_div_of_common_origin atX atY dx dy
  have limitYZ := tendsto_hyperbolic_dist_div_of_common_origin atY atZ dy dz
  have limitXZ := tendsto_hyperbolic_dist_div_of_common_origin atX atZ dx dz
  have limitTurn : Tendsto (fun t => (dist (x t) (y t) + dist (y t) (z t) - dist (x t) (z t)) / t)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 limitDefect) := by
    simpa only [sub_div, add_div] using (limitXY.add limitYZ).sub limitXZ
  have costSlope : Tendsto (fun t => (cost t - cost 0) / t) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using stationary.tendsto_slope_zero_right
  refine ⟨σ, σpos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, costSlope.eventually (eventually_lt_nhds σpos),
    limitXY.eventually (eventually_gt_nhds (smaller (min_le_left _ _))),
    limitYZ.eventually (eventually_gt_nhds (smaller ((min_le_right _ _).trans (min_le_left _ _)))),
    limitTurn.eventually (eventually_gt_nhds (smaller ((min_le_right _ _).trans (min_le_right _ _))))] with
      t atTime atCost atLeft atRight atTurn
  have time : 0 < t := atTime
  have little := (div_lt_iff₀ time).mp atCost
  have enoughLeft := (lt_div_iff₀ time).mp atLeft
  have enoughRight := (lt_div_iff₀ time).mp atRight
  have enoughTurn := (lt_div_iff₀ time).mp atTurn
  exact lt_min (by linarith) (lt_min (by linarith) (by linarith))

/-- Extending the two sides of a corner along their geodesics can
only increase the lower bound obtained from shorter subsegments. -/
theorem min_corner_defect_le_of_geodesic_subsegments
    (farLeft nearLeft joint nearRight farRight : ℍ)
    (onLeft : dist farLeft joint = dist farLeft nearLeft + dist nearLeft joint)
    (onRight : dist joint farRight = dist joint nearRight + dist nearRight farRight) :
    min (dist nearLeft joint) (min (dist joint nearRight)
        (dist nearLeft joint + dist joint nearRight - dist nearLeft nearRight)) ≤
      min (dist farLeft joint) (min (dist joint farRight)
        (dist farLeft joint + dist joint farRight - dist farLeft farRight)) := by
  have across : dist farLeft farRight ≤ dist farLeft nearLeft + dist nearLeft nearRight + dist nearRight farRight := by
    linarith only [dist_triangle farLeft nearLeft farRight, dist_triangle nearLeft nearRight farRight]
  apply min_le_min
  · linarith only [onLeft, dist_nonneg (x := farLeft) (y := nearLeft)]
  · apply min_le_min
    · linarith only [onRight, dist_nonneg (x := nearRight) (y := farRight)]
    · linarith only [onLeft, onRight, across]

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WNExternal.OpenAI.Polyhedron
open scoped UpperHalfPlane

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusHyperbolicCornerVariation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}
variable {B : PositionedRegularCut v a} {i : Bool} {n m : ℤ} {f : CoverCell v 1 3}

private theorem ClippedOrbitFaceArc.length_eq_dist_idealEndpoints
    (arc : ClippedOrbitFaceArc B g i n f) (finish : Bool) :
    arc.hyperbolicLength = dist (arc.idealEndpoint (!finish)) (arc.idealEndpoint finish) := by
  cases finish
  · exact dist_comm _ _
  · rfl

/-- The comparison with the stationary cost can use short portions
of the two clipped geodesics issuing from the joint. -/
theorem ClippedOrbitFaceArc.cornerSaving_ge_of_subsegments
    (left : ClippedOrbitFaceArc B g i n f) (right : ClippedOrbitFaceArc B g i m f)
    (r s : Bool) (meet : left.idealEndpoint r = right.idealEndpoint s)
    (x z : ℍ)
    (onLeft : dist (left.idealEndpoint (!r)) (left.idealEndpoint r) =
      dist (left.idealEndpoint (!r)) x + dist x (left.idealEndpoint r))
    (onRight : dist (left.idealEndpoint r) (right.idealEndpoint (!s)) =
      dist (left.idealEndpoint r) z + dist z (right.idealEndpoint (!s))) :
    min (dist x (left.idealEndpoint r)) (min (dist (left.idealEndpoint r) z)
      (dist x (left.idealEndpoint r) + dist (left.idealEndpoint r) z - dist x z)) ≤
        left.cornerSaving right r s := by
  dsimp only [ClippedOrbitFaceArc.cornerSaving]
  rw [left.length_eq_dist_idealEndpoints r, right.length_eq_dist_idealEndpoints (!s),
    Bool.not_not, ← meet]
  exact min_corner_defect_le_of_geodesic_subsegments (left.idealEndpoint (!r)) x (left.idealEndpoint r)
    z (right.idealEndpoint (!s)) onLeft onRight

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.tendsto_hyperbolic_dist_div_of_common_origin
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.eventually_corner_saving_gt_stationary_cost_of_velocities

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ClippedOrbitFaceArc.cornerSaving_ge_of_subsegments
