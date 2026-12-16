import WellNestedWordProblem.AnnulusSplitting.ProjectiveContactKinematics
import WellNestedWordProblem.AnnulusSplitting.HyperbolicCornerVariation
import Mathlib.Analysis.Complex.RealDeriv

/-! A nonzero determinant of two projective velocities yields a
first-order hyperbolic shortening at their contact. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set Filter
open scoped UpperHalfPlane Topology

noncomputable section

/-- Extend the chart away from the open set on which its formula
defines a point in the upper half-plane. -/
def chartPoint (p : Coordinates) : ℍ :=
  if h : 0 < p.1 + p.2.1 ∧ 0 < quadratic p then point p h.1 h.2 else
    ⟨Complex.I, by simp⟩

@[simp] theorem chartPoint_of_inTriangle (p : Coordinates) (inside : InTriangle p) :
    chartPoint p = point p inside.finite inside.quadratic_pos := by
  rw [chartPoint, dite_eq_left ⟨inside.finite, inside.quadratic_pos⟩]

private theorem eventually_positive_chart
    {p : ℝ → Coordinates} (continuous : ContinuousAt p 0) (inside : InTriangle (p 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (p t).1 + (p t).2.1 ∧ 0 < quadratic (p t) := by
  have sum : ContinuousAt (fun t => (p t).1 + (p t).2.1) 0 := continuous.fst.add continuous.snd.fst
  have quad : ContinuousAt (fun t => quadratic (p t)) 0 := by
    unfold quadratic
    exact (continuous.fst.mul continuous.snd.fst).add (sum.mul continuous.snd.snd)
  exact (sum.tendsto.eventually (eventually_gt_nhds inside.finite)).and
    (quad.tendsto.eventually (eventually_gt_nhds inside.quadratic_pos))

/-- Along a differentiable path issuing in an ordinary point of the
triangle the change to the complex half-plane chart is differentiable. -/
theorem differentiableAt_chartPoint
    {p : ℝ → Coordinates} (differentiable : DifferentiableAt ℝ p 0) (inside : InTriangle (p 0)) :
    DifferentiableAt ℝ (fun t => (chartPoint (p t) : ℂ)) 0 := by
  let denom (t : ℝ) := (p t).1 + (p t).2.1
  have dd : DifferentiableAt ℝ denom 0 := differentiable.fst.add differentiable.snd.fst
  have dq : DifferentiableAt ℝ (fun t => quadratic (p t)) 0 := by
    unfold quadratic
    exact (differentiable.fst.mul differentiable.snd.fst).add (dd.mul differentiable.snd.snd)
  have dr := differentiable.snd.fst.div dd inside.finite.ne'
  have di := (dq.sqrt inside.quadratic_pos.ne').div dd inside.finite.ne'
  have pair : DifferentiableAt ℝ
      (fun t => Complex.ofReal ((p t).2.1 / denom t) +
        Complex.ofReal (Real.sqrt (quadratic (p t)) / denom t) * Complex.I) 0 :=
    (Complex.differentiable_ofReal.differentiableAt.comp 0 dr).add
      ((Complex.differentiable_ofReal.differentiableAt.comp 0 di).mul (differentiableAt_const _))
  refine pair.congr_of_eventuallyEq ?_
  filter_upwards [eventually_positive_chart differentiable.continuousAt inside] with t valid
  rw [chartPoint, dite_eq_left valid]
  change Complex.mk _ _ = _
  rw [Complex.mk_eq_add_mul_I]

private def coordinatesOfComplex (w : ℂ) : Coordinates :=
  let p := (1 - w.re, w.re, w.re ^ 2 + w.im ^ 2 - w.re)
  (total p)⁻¹ • p

private theorem differentiableAt_coordinatesOfComplex (w : ℍ) :
    DifferentiableAt ℝ coordinatesOfComplex (w : ℂ) := by
  let raw (w : ℂ) : Coordinates := (1 - w.re, w.re, w.re ^ 2 + w.im ^ 2 - w.re)
  have re : DifferentiableAt ℝ Complex.re (w : ℂ) := Complex.reCLM.differentiableAt
  have im : DifferentiableAt ℝ Complex.im (w : ℂ) := Complex.imCLM.differentiableAt
  have dr : DifferentiableAt ℝ raw (w : ℂ) :=
    ((differentiableAt_const _).sub re).prodMk (re.prodMk ((re.pow 2).add (im.pow 2) |>.sub re))
  have dt : DifferentiableAt ℝ (fun z => total (raw z)) (w : ℂ) :=
    (dr.fst.add dr.snd.fst).add dr.snd.snd
  exact (dt.inv (total_raw_pos w).ne').smul dr

private theorem recover_projective_velocity
    {p : ℝ → Coordinates} {w : Coordinates} {u : ℂ} (hp : HasDerivAt p w 0)
    (inside : InTriangle (p 0)) (normalized : ∀ᶠ t in 𝓝 (0 : ℝ), total (p t) = 1)
    (hu : HasDerivAt (fun t => (chartPoint (p t) : ℂ)) u 0) :
    fderiv ℝ coordinatesOfComplex (chartPoint (p 0) : ℂ) u = w := by
  have deriv := (differentiableAt_coordinatesOfComplex (chartPoint (p 0))).hasFDerivAt.comp_hasDerivAt 0 hu
  apply HasDerivAt.unique _ hp
  refine deriv.congr_of_eventuallyEq ?_
  filter_upwards [eventually_positive_chart hp.continuousAt inside, normalized] with t valid unit
  change p t = coordinates (chartPoint (p t))
  symm
  rw [chartPoint, dite_eq_left valid]
  exact coordinates_point (p t) valid.1 valid.2 unit

set_option maxHeartbeats 1300000 in
/-- The angle saving of three projective trajectories dominates a
stationary cost when their two relative velocity vectors are
independent in the normalized plane. -/
theorem eventually_projective_corner_saving_gt_stationary_cost
    {x y z : ℝ → Coordinates} {p ux uy uz : Coordinates}
    (atX : x 0 = p) (atY : y 0 = p) (atZ : z 0 = p) (inside : InTriangle p)
    (dx : HasDerivAt x ux 0) (dy : HasDerivAt y uy 0) (dz : HasDerivAt z uz 0)
    (unitX : ∀ᶠ t in 𝓝 (0 : ℝ), total (x t) = 1)
    (unitY : ∀ᶠ t in 𝓝 (0 : ℝ), total (y t) = 1)
    (unitZ : ∀ᶠ t in 𝓝 (0 : ℝ), total (z t) = 1)
    (turn : determinant p (ux - uy) (uz - uy) ≠ 0)
    {cost : ℝ → ℝ} (stationary : HasDerivAt cost 0 0) :
    let a := chartPoint ∘ x
    let b := chartPoint ∘ y
    let c := chartPoint ∘ z
    ∃ σ > 0, ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      cost t - cost 0 + σ * t < min (dist (a t) (b t)) (min (dist (b t) (c t))
        (dist (a t) (b t) + dist (b t) (c t) - dist (a t) (c t))) := by
  have inX : InTriangle (x 0) := atX.symm ▸ inside
  have inY : InTriangle (y 0) := atY.symm ▸ inside
  have inZ : InTriangle (z 0) := atZ.symm ▸ inside
  have hx := (differentiableAt_chartPoint dx.differentiableAt inX).hasDerivAt
  have hy := (differentiableAt_chartPoint dy.differentiableAt inY).hasDerivAt
  have hz := (differentiableAt_chartPoint dz.differentiableAt inZ).hasDerivAt
  let u := deriv (fun t => (chartPoint (x t) : ℂ)) 0
  let v := deriv (fun t => (chartPoint (y t) : ℂ)) 0
  let w := deriv (fun t => (chartPoint (z t) : ℂ)) 0
  let L := fderiv ℝ coordinatesOfComplex (chartPoint p : ℂ)
  have imageU : L u = ux := by
    simpa only [atX] using recover_projective_velocity dx inX unitX hx
  have imageV : L v = uy := by
    simpa only [atY] using recover_projective_velocity dy inY unitY hy
  have imageW : L w = uz := by
    simpa only [atZ] using recover_projective_velocity dz inZ unitZ hz
  have first : L (u - v) = ux - uy := by rw [map_sub, imageU, imageV]
  have second : L (v - w) = uy - uz := by rw [map_sub, imageV, imageW]
  have strict : ‖u - w‖ < ‖u - v‖ + ‖v - w‖ := by
    rw [← sub_add_sub_cancel u v w]
    apply norm_add_lt_of_not_sameRay
    intro same
    have scaled := congrArg L (norm_add_eq_iff_real.mp same.norm_add)
    rw [map_smul, map_smul, first, second] at scaled
    by_cases vanishes : v - w = 0
    · rw [vanishes, map_zero] at second
      have same : uz = uy := (sub_eq_zero.mp second.symm).symm
      exact turn (by simp [same, determinant])
    · have scaledDet := congrArg (fun t => determinant p t (uz - uy)) scaled
      have mulZero : ‖v - w‖ * determinant p (ux - uy) (uz - uy) = 0 := by
        have detScale (q a b : Coordinates) (r : ℝ) :
            determinant q (r • a) b = r * determinant q a b := by
          simp [determinant]
          ring
        have detOpposite (q a b : Coordinates) : determinant q (a - b) (b - a) = 0 := by
          simp [determinant]
          ring
        simpa only [detScale, detOpposite, mul_zero] using scaledDet
      exact (mul_ne_zero (norm_ne_zero_iff.mpr vanishes) turn) mulZero
  exact eventually_corner_saving_gt_stationary_cost_of_velocities
    (congrArg chartPoint atX) (congrArg chartPoint atY) (congrArg chartPoint atZ)
    hx hy hz strict stationary


private theorem total_blend_of_unit (r : ℝ) {p q : Coordinates} (hp : total p = 1)
    (hq : total q = 1) : total (blend r p q) = 1 := by
  calc
    _ = (1 - r) * total p + r * total q := by simp [total, blend]; ring
    _ = 1 := by rw [hp, hq]; ring

private theorem coordinates_chartPoint (p : Coordinates) (inside : InTriangle p) :
    coordinates (chartPoint p) = p := by
  rw [chartPoint_of_inTriangle p inside]
  exact coordinates_point p inside.finite inside.quadratic_pos inside.unit

set_option maxHeartbeats 1300000 in
/-- Two chords issuing at a shared mark and crossing after perturbation
have a joint and two points on the prescribed sides of that joint
whose hyperbolic lengths and triangle defect dominate a stationary cost.
The coordinate identities locate the three points on the actual chords. -/
theorem eventually_departing_chord_probe_saving
    {a b c d : ℝ → Coordinates} {da db dc dd : Coordinates}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hc : HasDerivAt c dc 0) (hd : HasDerivAt d dd 0)
    (inA : ∀ t, InTriangle (a t)) (inB : ∀ t, InTriangle (b t))
    (inC : ∀ t, InTriangle (c t)) (inD : ∀ t, InTriangle (d t))
    (start : a 0 = c 0) (depart : determinant (a 0) (b 0) (d 0) ≠ 0)
    (motionLeft : determinant (a 0) (d 0) (da - dc) ≠ 0)
    (motionRight : determinant (c 0) (b 0) (dc - da) ≠ 0)
    (cross : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      determinant (a t) (b t) (c t) * determinant (a t) (b t) (d t) < 0 ∧
        determinant (c t) (d t) (a t) * determinant (c t) (d t) (b t) < 0)
    {cost : ℝ → ℝ} (stationary : HasDerivAt cost 0 0) (leftSide rightSide : Bool) :
    let r := fun t => lineIntersectionParameter (a t) (b t) (c t) (d t)
    let s := fun t => lineIntersectionParameter (c t) (d t) (a t) (b t)
    ∃ σ > 0, ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      let u := contactProbeFactor leftSide * r t
      let v := contactProbeFactor rightSide * s t
      let joint := chartPoint (blend (r t) (a t) (b t))
      let x := chartPoint (blend u (a t) (b t))
      let z := chartPoint (blend v (c t) (d t))
      r t ∈ Ioo 0 (1 / 2) ∧ s t ∈ Ioo 0 (1 / 2) ∧ u ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        coordinates joint = blend (r t) (a t) (b t) ∧
        coordinates joint = blend (s t) (c t) (d t) ∧
        coordinates x = blend u (a t) (b t) ∧ coordinates z = blend v (c t) (d t) ∧
        cost t - cost 0 + σ * t < min (dist x joint) (min (dist joint z)
          (dist x joint + dist joint z - dist x z)) := by
  dsimp only
  let r (t : ℝ) := lineIntersectionParameter (a t) (b t) (c t) (d t)
  let s (t : ℝ) := lineIntersectionParameter (c t) (d t) (a t) (b t)
  have depart' : determinant (c 0) (d 0) (b 0) ≠ 0 := by
    have skew : determinant (c 0) (d 0) (b 0) = -determinant (a 0) (b 0) (d 0) := by
      rw [← start]
      simp [determinant]
      ring
    rw [skew]
    exact neg_ne_zero.mpr depart
  have hr := hasDerivAt_lineIntersectionParameter_at_contact ha hb hc hd start depart
  have hs := hasDerivAt_lineIntersectionParameter_at_contact hc hd ha hb start.symm depart'
  have r0 : r 0 = 0 := lineIntersectionParameter_zero_of_same_start start
  have s0 : s 0 = 0 := lineIntersectionParameter_zero_of_same_start start.symm
  have crossing : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      r t ∈ Ioo 0 1 ∧ s t ∈ Ioo 0 1 ∧ blend (r t) (a t) (b t) = blend (s t) (c t) (d t) := by
    filter_upwards [cross] with t across
    exact lineIntersectionParameters_of_opposite_sides _ _ _ _
      (inA t).unit (inB t).unit (inC t).unit (inD t).unit across.1 across.2
  obtain ⟨jointVelocity, leftVelocity, rightVelocity, turn⟩ := contact_probes_have_independent_velocities
    ha hb hc hd hr hs r0 s0 start (div_ne_zero motionLeft depart) (div_ne_zero motionRight depart')
    depart (crossing.mono fun _ h => h.2.2) leftSide rightSide
  have atLeft : blend (contactProbeFactor leftSide * r 0) (a 0) (b 0) = a 0 := by
    simp [r0, blend]
  have atJoint : blend (r 0) (a 0) (b 0) = a 0 := by
    simp [r0, blend]
  have atRight : blend (contactProbeFactor rightSide * s 0) (c 0) (d 0) = a 0 := by
    simp [s0, blend, start]
  obtain ⟨σ, pos, saving⟩ := eventually_projective_corner_saving_gt_stationary_cost
    atLeft atJoint atRight (inA 0)
    leftVelocity jointVelocity rightVelocity
    (Eventually.of_forall fun t => total_blend_of_unit _ (inA t).unit (inB t).unit)
    (Eventually.of_forall fun t => total_blend_of_unit _ (inA t).unit (inB t).unit)
    (Eventually.of_forall fun t => total_blend_of_unit _ (inC t).unit (inD t).unit) turn stationary
  have smallR : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, r t < 1 / 2 := by
    have near : ∀ᶠ t in 𝓝 (0 : ℝ), r t < 1 / 2 :=
      hr.continuousAt.eventually_lt (continuousAt_const) (by change r 0 < _; rw [r0]; norm_num)
    exact near.filter_mono nhdsWithin_le_nhds
  have smallS : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, s t < 1 / 2 := by
    have near : ∀ᶠ t in 𝓝 (0 : ℝ), s t < 1 / 2 :=
      hs.continuousAt.eventually_lt (continuousAt_const) (by change s 0 < _; rw [s0]; norm_num)
    exact near.filter_mono nhdsWithin_le_nhds
  refine ⟨σ, pos, ?_⟩
  filter_upwards [crossing, smallR, smallS, saving] with t atCross nearR nearS lengthBound
  have smallR : r t ∈ Ioo 0 (1 / 2) := ⟨atCross.1.1, nearR⟩
  have smallS : s t ∈ Ioo 0 (1 / 2) := ⟨atCross.2.1.1, nearS⟩
  have leftInside := contactProbeParameter_mem smallR leftSide
  have rightInside := contactProbeParameter_mem smallS rightSide
  have joint := coordinates_chartPoint _
    (blend_mem (inA t) (inB t) (Ioo_subset_Icc_self atCross.1))
  refine ⟨smallR, smallS, leftInside, rightInside, joint, joint.trans atCross.2.2, ?_, ?_, lengthBound⟩
  · exact coordinates_chartPoint _ (blend_mem (inA t) (inB t) (Ioo_subset_Icc_self leftInside))
  · exact coordinates_chartPoint _ (blend_mem (inC t) (inD t) (Ioo_subset_Icc_self rightInside))


end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.eventually_projective_corner_saving_gt_stationary_cost

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.eventually_departing_chord_probe_saving
