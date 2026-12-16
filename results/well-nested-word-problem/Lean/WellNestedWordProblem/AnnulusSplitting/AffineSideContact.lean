import WellNestedWordProblem.AnnulusSplitting.ProjectiveCornerVariation
import WNNormalPatternIdealChordVariation
import WNNormalPatternProjectiveArcLength

/-! The endpoints of a perturbed cut move at prescribed signed arclength
velocities. On a shared side, distinct velocities make both intersection
parameters at a departing contact nondegenerate. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Set Filter WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped Topology UpperHalfPlane

noncomputable section

/-- A mark moving on the directed open edge at constant signed arclength velocity. -/
def DirectedSide.affinePoint (s : DirectedSide) (offset velocity t : ℝ) : ℍ :=
  s.pointAtArclength (offset + t * velocity)

@[simp] theorem DirectedSide.affinePoint_zero (s : DirectedSide) (offset velocity : ℝ) :
    s.affinePoint offset velocity 0 = s.pointAtArclength offset := by
  simp [DirectedSide.affinePoint]

theorem DirectedSide.pointAtArclength_injective (s : DirectedSide) :
    Function.Injective s.pointAtArclength := by
  intro r t same
  have distance := s.dist_point_eq (positionAtArclength r) (positionAtArclength t)
  change dist (s.pointAtArclength r) (s.pointAtArclength t) = _ at distance
  rw [same, dist_self, sideCoordinate_positionAtArclength, sideCoordinate_positionAtArclength] at distance
  exact dist_eq_zero.mp distance.symm

namespace Projective

private def arclengthParameter (r : ℝ) : ℝ :=
  Real.exp (2 * r) / (1 + Real.exp (2 * r))

private def arclengthProjectiveSlope (r : ℝ) : ℝ :=
  2 * Real.exp (2 * r) / (1 + Real.exp (2 * r)) ^ 2

private theorem arclengthProjectiveSlope_pos (r : ℝ) : 0 < arclengthProjectiveSlope r := by
  unfold arclengthProjectiveSlope
  positivity

private theorem sideParameter_positionAtArclength (r : ℝ) :
    sideParameter (positionAtArclength r).val = arclengthParameter r := by
  let e := Real.exp r
  have ePos : 0 < e := Real.exp_pos r
  have den : 0 < 1 + e := by positivity
  have den' : 0 < 1 + e * e := by positivity
  have rest : 1 - e / (1 + e) = 1 / (1 + e) := by
    field_simp [den.ne']
    ring
  unfold sideParameter arclengthParameter
  change (e / (1 + e)) ^ 2 / ((e / (1 + e)) ^ 2 + (1 - e / (1 + e)) ^ 2) =
    Real.exp (2 * r) / (1 + Real.exp (2 * r))
  rw [rest, two_mul, Real.exp_add]
  change (e / (1 + e)) ^ 2 / ((e / (1 + e)) ^ 2 + (1 / (1 + e)) ^ 2) = e * e / (1 + e * e)
  have divisor : 0 < (e / (1 + e)) ^ 2 + (1 / (1 + e)) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (one_div_pos.mpr den))
  field_simp [den.ne', den'.ne', divisor.ne']
  ring

private theorem arclengthParameter_mem (r : ℝ) : arclengthParameter r ∈ Ioo 0 1 := by
  rw [← sideParameter_positionAtArclength]
  exact sideParameter_mem (positionAtArclength r).property

private theorem coordinates_pointAtArclength (s : DirectedSide) (r : ℝ) :
    coordinates (s.pointAtArclength r) = directedAffine s (arclengthParameter r) := by
  rw [DirectedSide.pointAtArclength, directed_side_coordinates, sideParameter_positionAtArclength]
  rfl

private theorem affinePoint_mem (s : DirectedSide) (base velocity t : ℝ) :
    InTriangle (coordinates (s.affinePoint base velocity t)) := by
  change InTriangle (coordinates (s.point (positionAtArclength (base + t * velocity))))
  apply directed_side_mem
  rcases s with ⟨side, reversed⟩
  rcases side with _ | (_ | _) <;> cases reversed <;> decide

private theorem hasDerivAt_arclengthParameter_affine (r v : ℝ) :
    HasDerivAt (fun t => arclengthParameter (r + t * v)) (arclengthProjectiveSlope r * v) 0 := by
  have line : HasDerivAt (fun t : ℝ => r + t * v) v 0 := by
    simpa only [id_eq, one_mul, zero_add] using
      (hasDerivAt_const (0 : ℝ) r).fun_add ((hasDerivAt_id 0).mul_const v)
  have exponential : HasDerivAt (fun t : ℝ => Real.exp (2 * (r + t * v)))
      (Real.exp (2 * r) * (2 * v)) 0 :=
    (Real.hasDerivAt_exp (2 * r)).comp_of_eq 0 (line.const_mul 2) (by simp)
  have denominator : HasDerivAt (fun t : ℝ => 1 + Real.exp (2 * (r + t * v)))
      (Real.exp (2 * r) * (2 * v)) 0 := by
    simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add exponential
  convert exponential.div denominator (by simp; positivity) using 1
  · rfl
  · simp only [zero_mul, add_zero, arclengthProjectiveSlope]
    rw [div_mul_eq_mul_div]
    congr 1
    ring

private theorem hasDerivAt_coordinates_affinePoint (s : DirectedSide) (r v : ℝ) :
    HasDerivAt (fun t => coordinates (s.affinePoint r v t))
      ((arclengthProjectiveSlope r * v) • (corner s.last - corner s.first)) 0 := by
  have moving := (hasDerivAt_arclengthParameter_affine r v).smul_const
    (corner s.last - corner s.first)
  convert (hasDerivAt_const (0 : ℝ) (corner s.first)).fun_add moving using 1
  · funext t
    rw [DirectedSide.affinePoint, coordinates_pointAtArclength]
    simp only [directedAffine, blend, sub_smul, one_smul, smul_sub]
    abel
  · simp

private theorem sideVelocity_det_ne_of_ne {s d : DirectedSide} (differentSide : s.side ≠ d.side)
    (near far v w : ℝ) (differentRate : v ≠ w) :
    determinant (coordinates (s.pointAtArclength near)) (coordinates (d.pointAtArclength far))
      ((arclengthProjectiveSlope near * v) • (corner s.last - corner s.first) -
        (arclengthProjectiveSlope near * w) • (corner s.last - corner s.first)) ≠ 0 := by
  rw [coordinates_pointAtArclength, coordinates_pointAtArclength, ← sub_smul, ← mul_sub]
  exact directedAffine_sideVelocity_det_ne differentSide _ (arclengthParameter_mem far)
    (mul_ne_zero (arclengthProjectiveSlope_pos near).ne' (sub_ne_zero.mpr differentRate))

/-- A point of intersection and a nearby point on each of its two
incident chords. The flags choose which side of the joint to use. -/
structure ChordCornerProbes (a b c d : ℍ) (leftSide rightSide : Bool) (bound : ℝ) where
  leftParam : ℝ
  rightParam : ℝ
  joint : ℍ
  leftPoint : ℍ
  rightPoint : ℍ
  leftParam_small : leftParam ∈ Ioo 0 (1 / 2)
  rightParam_small : rightParam ∈ Ioo 0 (1 / 2)
  joint_left : coordinates joint = blend leftParam (coordinates a) (coordinates b)
  joint_right : coordinates joint = blend rightParam (coordinates c) (coordinates d)
  on_left : coordinates leftPoint =
    blend (contactProbeFactor leftSide * leftParam) (coordinates a) (coordinates b)
  on_right : coordinates rightPoint =
    blend (contactProbeFactor rightSide * rightParam) (coordinates c) (coordinates d)
  saving : bound < min (dist leftPoint joint) (min (dist joint rightPoint)
    (dist leftPoint joint + dist joint rightPoint - dist leftPoint rightPoint))


private theorem arclength_contact_determinant_ne {s d e : DirectedSide}
    (left : s.side ≠ d.side) (right : s.side ≠ e.side) {r u w va vb vd : ℝ}
    (far : d.pointAtArclength u ≠ e.pointAtArclength w) :
    determinant (coordinates (s.affinePoint r va 0)) (coordinates (d.affinePoint u vb 0))
      (coordinates (e.affinePoint w vd 0)) ≠ 0 := by
  simp only [DirectedSide.affinePoint_zero, coordinates_pointAtArclength]
  apply directedAffine_det_ne_of_other_endpoints left right
    (arclengthParameter_mem _) (arclengthParameter_mem _) (arclengthParameter_mem _)
  simpa only [← coordinates_pointAtArclength] using coordinates_injective.ne far

/-- At a departing contact the canonical intersection parameters tend
to the common starting mark in their two affine parametrizations. -/
theorem arclength_contact_parameters_at_zero {s d e : DirectedSide}
    (left : s.side ≠ d.side) (right : s.side ≠ e.side)
    {r u w va vb vc vd : ℝ} (far : d.pointAtArclength u ≠ e.pointAtArclength w) :
    let a := fun t => coordinates (s.affinePoint r va t)
    let b := fun t => coordinates (d.affinePoint u vb t)
    let c := fun t => coordinates (s.affinePoint r vc t)
    let d' := fun t => coordinates (e.affinePoint w vd t)
    let l := fun t => lineIntersectionParameter (a t) (b t) (c t) (d' t)
    let k := fun t => lineIntersectionParameter (c t) (d' t) (a t) (b t)
    ContinuousAt l 0 ∧ l 0 = 0 ∧ ContinuousAt k 0 ∧ k 0 = 0 := by
  let a := fun t => coordinates (s.affinePoint r va t)
  let b := fun t => coordinates (d.affinePoint u vb t)
  let c := fun t => coordinates (s.affinePoint r vc t)
  let d' := fun t => coordinates (e.affinePoint w vd t)
  have same : a 0 = c 0 := by simp [a, c]
  have depart : determinant (a 0) (b 0) (d' 0) ≠ 0 :=
    arclength_contact_determinant_ne left right far
  have reverse : determinant (c 0) (d' 0) (b 0) ≠ 0 := by
    rw [← same, determinant_swap_last]
    exact neg_ne_zero.mpr depart
  have ha := hasDerivAt_coordinates_affinePoint s r va
  have hb := hasDerivAt_coordinates_affinePoint d u vb
  have hc := hasDerivAt_coordinates_affinePoint s r vc
  have hd := hasDerivAt_coordinates_affinePoint e w vd
  exact ⟨(hasDerivAt_lineIntersectionParameter_at_contact ha hb hc hd same depart).continuousAt,
    lineIntersectionParameter_zero_of_same_start same,
    (hasDerivAt_lineIntersectionParameter_at_contact hc hd ha hb same.symm reverse).continuousAt,
    lineIntersectionParameter_zero_of_same_start same.symm⟩

set_option maxHeartbeats 1300000 in
/-- A departing contact with unequal velocities on its common side gives
short probes with a uniform positive first-order saving. The same saving
works for all four choices of directions away from the intersection. -/
theorem eventually_arclength_contact_probes {s d e : DirectedSide}
    (left : s.side ≠ d.side) (right : s.side ≠ e.side)
    {r u w va vb vc vd : ℝ} (differentRate : va ≠ vc)
    (far : d.pointAtArclength u ≠ e.pointAtArclength w)
    (cross : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      ChordsCross (s.affinePoint r va t) (d.affinePoint u vb t)
        (s.affinePoint r vc t) (e.affinePoint w vd t))
    {cost : ℝ → ℝ} (stationary : HasDerivAt cost 0 0) :
    ∃ σ > 0, ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, ∀ leftSide rightSide : Bool,
      Nonempty (ChordCornerProbes (s.affinePoint r va t) (d.affinePoint u vb t)
        (s.affinePoint r vc t) (e.affinePoint w vd t)
        leftSide rightSide (cost t - cost 0 + σ * t)) := by
  let a := s.affinePoint r va
  let b := d.affinePoint u vb
  let c := s.affinePoint r vc
  let d' := e.affinePoint w vd
  have same : coordinates (a 0) = coordinates (c 0) := by simp [a, c]
  have depart : determinant (coordinates (a 0)) (coordinates (b 0)) (coordinates (d' 0)) ≠ 0 :=
    arclength_contact_determinant_ne left right far
  have oneChoice (leftSide rightSide : Bool) : ∃ σ > 0, ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      Nonempty (ChordCornerProbes (a t) (b t) (c t) (d' t)
        leftSide rightSide (cost t - cost 0 + σ * t)) := by
    obtain ⟨σ, positive, bound⟩ := eventually_departing_chord_probe_saving
      (hasDerivAt_coordinates_affinePoint s r va) (hasDerivAt_coordinates_affinePoint d u vb)
      (hasDerivAt_coordinates_affinePoint s r vc) (hasDerivAt_coordinates_affinePoint e w vd)
      (affinePoint_mem s r va) (affinePoint_mem d u vb) (affinePoint_mem s r vc) (affinePoint_mem e w vd)
      same depart
      (by simpa only [DirectedSide.affinePoint_zero] using sideVelocity_det_ne_of_ne right r w va vc differentRate)
      (by simpa only [DirectedSide.affinePoint_zero] using sideVelocity_det_ne_of_ne left r u vc va differentRate.symm)
      cross stationary leftSide rightSide
    refine ⟨σ, positive, ?_⟩
    filter_upwards [bound] with t witness
    obtain ⟨smallLeft, smallRight, _, _, jointLeft, jointRight, onLeft, onRight, saving⟩ := witness
    exact ⟨⟨_, _, _, _, _, smallLeft, smallRight, jointLeft, jointRight, onLeft, onRight, saving⟩⟩
  choose σ pos bounds using oneChoice
  let margin := min (min (σ false false) (σ false true)) (min (σ true false) (σ true true))
  have marginLe (l r : Bool) : margin ≤ σ l r := by
    unfold margin
    cases l <;> cases r <;> simp
  refine ⟨margin, lt_min (lt_min (pos _ _) (pos _ _)) (lt_min (pos _ _) (pos _ _)), ?_⟩
  filter_upwards [bounds false false, bounds false true, bounds true false, bounds true true,
    self_mem_nhdsWithin] with t ff ft tf tt time
  intro l r
  have choice : Nonempty (ChordCornerProbes (a t) (b t) (c t) (d' t) l r
      (cost t - cost 0 + σ l r * t)) := by
    cases l <;> cases r
    · exact ff
    · exact ft
    · exact tf
    · exact tt
  obtain ⟨probe⟩ := choice
  have comparison : cost t - cost 0 + margin * t ≤ cost t - cost 0 + σ l r * t :=
    add_le_add_right (mul_le_mul_of_nonneg_right (marginLe l r) (le_of_lt time)) _
  exact ⟨{ probe with saving := comparison.trans_lt probe.saving }⟩

end Projective

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.eventually_arclength_contact_probes

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.arclength_contact_parameters_at_zero
