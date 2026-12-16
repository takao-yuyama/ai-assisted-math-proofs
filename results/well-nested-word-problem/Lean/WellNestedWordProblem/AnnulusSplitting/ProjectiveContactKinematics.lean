import WNNormalPatternIdealUncrossing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! At a contact of two chords, the intersection parameters are smooth
while the two limiting lines have different directions. Moving a fixed
fraction of a parameter along each chord gives points with independent
relative velocities at the contact. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set Filter
open scoped Topology

noncomputable section

/-- The affine parameter on the first line where it meets the second. -/
def lineIntersectionParameter (a b c d : Coordinates) : ℝ :=
  determinant c d a / (determinant c d a - determinant c d b)

private theorem determinant_last_blend (r : ℝ) (x y a b : Coordinates) :
    determinant x y (blend r a b) = (1 - r) * determinant x y a + r * determinant x y b := by
  simp [determinant, blend]
  ring

private theorem determinant_repeat_first (a b : Coordinates) : determinant a b a = 0 := by
  simp [determinant]
  ring

private theorem determinant_repeat_second (a b : Coordinates) : determinant a b b = 0 := by
  simp [determinant]
  ring

/-- Any meeting with the other line has the determinant parameter
when the two signed distances differ. -/
theorem lineIntersectionParameter_eq_of_blend_eq {a b c d : Coordinates} {r s : ℝ}
    (meet : blend r a b = blend s c d)
    (denom : determinant c d a - determinant c d b ≠ 0) :
    lineIntersectionParameter a b c d = r := by
  have h := congrArg (determinant c d) meet
  rw [determinant_last_blend, determinant_last_blend, determinant_repeat_first,
    determinant_repeat_second, mul_zero, mul_zero, add_zero] at h
  apply (div_eq_iff denom).mpr
  nlinarith only [h]

/-- At a transverse meeting, both parameters of the intersection are
given by the determinant formula. -/
theorem lineIntersectionParameters_of_opposite_sides (a b c d : Coordinates)
    (unit_a : total a = 1) (unit_b : total b = 1)
    (unit_c : total c = 1) (unit_d : total d = 1)
    (acrossA : determinant a b c * determinant a b d < 0)
    (acrossB : determinant c d a * determinant c d b < 0) :
    lineIntersectionParameter a b c d ∈ Ioo 0 1 ∧
      lineIntersectionParameter c d a b ∈ Ioo 0 1 ∧
      blend (lineIntersectionParameter a b c d) a b = blend (lineIntersectionParameter c d a b) c d := by
  have distinct (x y : ℝ) (prod : x * y < 0) : x - y ≠ 0 := by
    intro eq
    rw [sub_eq_zero.mp eq] at prod
    exact prod.not_ge (mul_self_nonneg y)
  obtain ⟨r, s, hr, hs, meet⟩ :=
    exists_blend_eq_of_opposite_sides a b c d unit_a unit_b unit_c unit_d acrossA acrossB
  rw [lineIntersectionParameter_eq_of_blend_eq meet (distinct _ _ acrossB),
    lineIntersectionParameter_eq_of_blend_eq meet.symm (distinct _ _ acrossA)]
  exact ⟨hr, hs, meet⟩

/-- Differentiating the determinant of three varying projective vectors. -/
theorem hasDerivAt_determinant {x y z : ℝ → Coordinates} {dx dy dz : Coordinates} {t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun s => determinant (x s) (y s) (z s))
      (determinant dx (y t) (z t) + determinant (x t) dy (z t) + determinant (x t) (y t) dz) t := by
  have one {f : ℝ → Coordinates} {df : Coordinates} (hf : HasDerivAt f df t) :
      HasDerivAt (fun q => (f q).1) df.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hf
  have two {f : ℝ → Coordinates} {df : Coordinates} (hf : HasDerivAt f df t) :
      HasDerivAt (fun q => (f q).2.1) df.2.1 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hf
  have three {f : ℝ → Coordinates} {df : Coordinates} (hf : HasDerivAt f df t) :
      HasDerivAt (fun q => (f q).2.2) df.2.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hf
  have h₁ := (one hx).mul (((two hy).mul (three hz)).sub ((three hy).mul (two hz)))
  have h₂ := (two hx).mul (((one hy).mul (three hz)).sub ((three hy).mul (one hz)))
  have h₃ := (three hx).mul (((one hy).mul (two hz)).sub ((two hy).mul (one hz)))
  convert (h₁.sub h₂).add h₃ using 1
  · rfl
  · simp only [determinant, Pi.mul_apply, Pi.sub_apply]
    ring

theorem lineIntersectionParameter_zero_of_same_start {a b c d : Coordinates} (start : a = c) :
    lineIntersectionParameter a b c d = 0 := by
  rw [start, lineIntersectionParameter, determinant_repeat_first, zero_div]

/-- The intersection parameter starts at zero, and its initial
velocity is the relative velocity of the two marks inserted in the
same determinant. -/
theorem hasDerivAt_lineIntersectionParameter_at_contact
    {a b c d : ℝ → Coordinates} {da db dc dd : Coordinates}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hc : HasDerivAt c dc 0) (hd : HasDerivAt d dd 0)
    (start : a 0 = c 0) (depart : determinant (a 0) (b 0) (d 0) ≠ 0) :
    HasDerivAt (fun t => lineIntersectionParameter (a t) (b t) (c t) (d t))
      (determinant (a 0) (d 0) (da - dc) / determinant (a 0) (b 0) (d 0)) 0 := by
  have subtract (x y z : Coordinates) : determinant x y (z - x) = determinant x y z := by
    simp [determinant]
    ring
  have zero (x y : Coordinates) : determinant x y 0 = 0 := by simp [determinant]
  have num : HasDerivAt (fun t => determinant (c t) (d t) (a t))
      (determinant (a 0) (d 0) (da - dc)) 0 := by
    have raw := hasDerivAt_determinant hc hd (ha.sub hc)
    have functionEq : (fun t => determinant (c t) (d t) ((a - c) t)) =
        (fun t => determinant (c t) (d t) (a t)) := funext fun t => subtract (c t) (d t) (a t)
    rw [functionEq] at raw
    simpa only [Pi.sub_apply, start, sub_self, zero, zero_add] using raw
  have denomEq : determinant (c 0) (d 0) (a 0) - determinant (c 0) (d 0) (b 0) =
      determinant (a 0) (b 0) (d 0) := by
    rw [start, determinant_repeat_first]
    simp [determinant]
    ring
  have denom := num.sub (hasDerivAt_determinant hc hd hb)
  have hne : ((fun t => determinant (c t) (d t) (a t)) -
      (fun t => determinant (c t) (d t) (b t))) 0 ≠ 0 := by rwa [Pi.sub_apply, denomEq]
  have ratio := num.div denom hne
  simp only [Pi.sub_apply] at ratio
  rw [denomEq, show determinant (c 0) (d 0) (a 0) = 0 by rw [start, determinant_repeat_first],
    zero_mul, sub_zero] at ratio
  convert ratio using 1 <;> first | rfl | field_simp [depart]

private theorem hasDerivAt_blend_at_zero
    {a b : ℝ → Coordinates} {r : ℝ → ℝ} {da db : Coordinates} {dr : ℝ}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0) (hr : HasDerivAt r dr 0) (h0 : r 0 = 0) :
    HasDerivAt (fun t => blend (r t) (a t) (b t)) (da + dr • (b 0 - a 0)) 0 := by
  convert ha.add (hr.smul (hb.sub ha)) using 1
  · funext t
    change blend (r t) (a t) (b t) = a t + r t • (b t - a t)
    simp only [blend, sub_smul, one_smul, smul_sub]
    abel
  · simp only [Pi.sub_apply, h0, zero_smul, zero_add]

/-- A point nearer the initial mark uses half the intersection
parameter. A point farther from the mark uses twice that parameter. -/
def contactProbeFactor (forward : Bool) : ℝ := if forward then 2 else 1 / 2

theorem contactProbeParameter_mem {r : ℝ} (small : r ∈ Ioo 0 (1 / 2)) (forward : Bool) :
    contactProbeFactor forward * r ∈ Ioo 0 1 := by
  cases forward <;> norm_num [contactProbeFactor] <;> constructor <;> linarith [small.1, small.2]

theorem contactProbeParameter_lt_iff {r : ℝ} (positive : 0 < r) (forward : Bool) :
    contactProbeFactor forward * r < r ↔ forward = false := by
  cases forward <;> simp [contactProbeFactor] <;> linarith

/-- The two signed probes can be chosen on either side of the joint.
Their initial relative velocities stay linearly independent in the
plane of normalized projective coordinates. -/
theorem contact_probes_have_independent_velocities
    {a b c d : ℝ → Coordinates} {r s : ℝ → ℝ} {da db dc dd : Coordinates} {dr ds : ℝ}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hc : HasDerivAt c dc 0) (hd : HasDerivAt d dd 0)
    (hr : HasDerivAt r dr 0) (hs : HasDerivAt s ds 0)
    (r0 : r 0 = 0) (s0 : s 0 = 0) (start : a 0 = c 0)
    (leftMoves : dr ≠ 0) (rightMoves : ds ≠ 0)
    (depart : determinant (a 0) (b 0) (d 0) ≠ 0)
    (meet : (fun t => blend (r t) (a t) (b t)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun t => blend (s t) (c t) (d t)))
    (leftSide rightSide : Bool) :
    let joint := fun t => blend (r t) (a t) (b t)
    let left := fun t => blend (contactProbeFactor leftSide * r t) (a t) (b t)
    let right := fun t => blend (contactProbeFactor rightSide * s t) (c t) (d t)
    let vJoint := da + dr • (b 0 - a 0)
    let vLeft := da + (contactProbeFactor leftSide * dr) • (b 0 - a 0)
    let vRight := dc + (contactProbeFactor rightSide * ds) • (d 0 - c 0)
    HasDerivAt joint vJoint 0 ∧ HasDerivAt left vLeft 0 ∧ HasDerivAt right vRight 0 ∧
      determinant (a 0) (vLeft - vJoint) (vRight - vJoint) ≠ 0 := by
  let vJ := da + dr • (b 0 - a 0)
  let vK := dc + ds • (d 0 - c 0)
  have joint := hasDerivAt_blend_at_zero ha hb hr r0
  have other := hasDerivAt_blend_at_zero hc hd hs s0
  have slopeEq : (fun t => t⁻¹ • (blend (r (0 + t)) (a (0 + t)) (b (0 + t)) -
      blend (r 0) (a 0) (b 0))) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun t => t⁻¹ • (blend (s (0 + t)) (c (0 + t)) (d (0 + t)) -
        blend (s 0) (c 0) (d 0))) := by
    filter_upwards [meet] with t eq
    have base : blend (r 0) (a 0) (b 0) = blend (s 0) (c 0) (d 0) := by
      simp [r0, s0, blend, start]
    simp only [zero_add, eq, base]
  have same : vJ = vK := tendsto_nhds_unique_of_eventuallyEq
    joint.tendsto_slope_zero_right other.tendsto_slope_zero_right slopeEq
  refine ⟨joint, hasDerivAt_blend_at_zero ha hb (hr.const_mul _) (by simp [r0]),
    hasDerivAt_blend_at_zero hc hd (hs.const_mul _) (by simp [s0]), ?_⟩
  change determinant (a 0)
    ((da + (contactProbeFactor leftSide * dr) • (b 0 - a 0)) - vJ)
    ((dc + (contactProbeFactor rightSide * ds) • (d 0 - c 0)) - vJ) ≠ 0
  have subLeft : (da + (contactProbeFactor leftSide * dr) • (b 0 - a 0)) - vJ =
      ((contactProbeFactor leftSide - 1) * dr) • (b 0 - a 0) := by
    simp only [vJ, sub_mul, one_mul, sub_smul]
    abel
  have subRight : (dc + (contactProbeFactor rightSide * ds) • (d 0 - c 0)) - vJ =
      ((contactProbeFactor rightSide - 1) * ds) • (d 0 - a 0) := by
    rw [same]
    simp only [vK, ← start, sub_mul, one_mul, sub_smul]
    abel
  rw [subLeft, subRight]
  have factors (t u : ℝ) (p x y : Coordinates) :
      determinant p (t • (x - p)) (u • (y - p)) = (t * u) * determinant p x y := by
    simp [determinant]
    ring
  rw [factors]
  have notOne (flag : Bool) : contactProbeFactor flag - 1 ≠ 0 := by
    cases flag <;> norm_num [contactProbeFactor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (notOne _) leftMoves)
    (mul_ne_zero (notOne _) rightMoves)) depart

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.hasDerivAt_lineIntersectionParameter_at_contact
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.contact_probes_have_independent_velocities
