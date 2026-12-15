import Marsh.EqualChordMass

/-! A rank-independent fork estimate for arbitrary pieces of a nearly full
radial loop, using a common positive tangential projection on short arcs. -/
namespace Marsh.RadialFork

open Set Finset
open Marsh.EqualChordMass
open scoped BigOperators

noncomputable abbrev frequency : ℝ := 2*Real.pi

theorem radial_periodic {r : ℝ → ℝ} (period : Function.Periodic r 1) :
    Function.Periodic (radial frequency r) 1 := by
  intro t
  have ht : frequency*(t+1) = frequency*t+2*Real.pi := by ring
  simp [radial,period t,ht]

theorem circular_chord_lower {r : ℝ → ℝ} (positive : ∀ t, 1 ≤ r t)
    (period : Function.Periodic r 1) {a b : ℝ} (hab : a ≤ b) (span : b-a ≤ 1) :
    2 * min (b-a) (1-(b-a)) ≤ ‖radial frequency r b-radial frequency r a‖ := by
  have cancel : frequency/Real.pi = 2 := by dsimp [frequency]; field_simp
  by_cases h : b-a ≤ 1/2
  · have short : frequency*(b-a) ≤ Real.pi := by
      dsimp [frequency]; nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
    have H := radial_chord_lower (r:=r) (a:=a) (b:=b) (ω:=frequency) (by positivity) hab short (positive _) (positive _)
    simpa [cancel, min_eq_left (by linarith : b-a ≤ 1-(b-a))] using H
  · have short : frequency*((a+1)-b) ≤ Real.pi := by
      dsimp [frequency]; nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (le_of_not_ge h))]
    have H := radial_chord_lower (r:=r) (a:=b) (b:=a+1) (ω:=frequency) (by positivity) (by linarith) short (positive _) (positive _)
    rw [cancel,radial_periodic period a,norm_sub_rev] at H
    rw [min_eq_right (by linarith : 1-(b-a) ≤ b-a)]
    linarith

private theorem sin_gain {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (hy : y ≤ 1/2) :
    (y-x)/2 ≤ Real.sin y-Real.sin x := by
  rcases eq_or_lt_of_le hxy with rfl | lt
  · simp
  obtain ⟨c,hc,slope⟩ := exists_deriv_eq_slope Real.sin lt Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn
  rw [Real.deriv_sin] at slope
  have h := Real.abs_cos_sub_cos_le c 0
  have cc : 0 ≤ c := hx.trans hc.1.le
  rw [Real.cos_zero,sub_zero,abs_of_nonneg cc] at h
  have coslow : 1/2 ≤ Real.cos c := by linarith [(abs_le.mp h).1,hc.2]
  rw [slope] at coslow
  have := (le_div_iff₀ (sub_pos.mpr lt)).mp coslow
  linarith

noncomputable def tangential (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun := projection (-Real.sin (frequency*a)) (Real.cos (frequency*a))
  map_add' _ _ := by simp [projection]; ring
  map_smul' _ _ := by simp [projection]; ring

theorem tangential_norm (a : ℝ) (z : ℝ × ℝ) : |tangential a z| ≤ 2*‖z‖ := by
  have h := projection_bound (-Real.sin (frequency*a)) (Real.cos (frequency*a)) z
  change |projection _ _ z| ≤ _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [abs_neg]; linarith [Real.abs_sin_le_one (frequency*a),Real.abs_cos_le_one (frequency*a)]

theorem short_positive_chord {r : ℝ → ℝ} {Q ρ a x y : ℝ} (positive : 1 ≤ r y)
    (hQ : 0 ≤ Q) (hangle : frequency*ρ ≤ 1/2) (hsize : Q*ρ ≤ 1/4)
    (ax : a ≤ x) (xy : x ≤ y) (stop : y ≤ a+ρ) (lip : |r y-r x| ≤ Q*(y-x)) :
    frequency/4*(y-x) ≤ tangential a (radial frequency r y - radial frequency r x) := by
  have hω : 0 < frequency := by positivity
  have hx : 0 ≤ frequency*(x-a) := mul_nonneg hω.le (sub_nonneg.mpr ax)
  have hxy : frequency*(x-a) ≤ frequency*(y-a) := by gcongr
  have hstop : frequency*(y-a) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith : y-a ≤ ρ) hω.le).trans hangle
  have gain := sin_gain hxy hx hstop
  have gain' : frequency*(y-x)/2 ≤ Real.sin (frequency*(y-a))-Real.sin (frequency*(x-a)) := by linarith [gain]
  have gain0 : 0 ≤ Real.sin (frequency*(y-a))-Real.sin (frequency*(x-a)) :=
    (by positivity : 0 ≤ frequency*(y-x)/2).trans gain'
  have d1 := mul_le_mul_of_nonneg_right positive gain0
  have sine : |Real.sin (frequency*(x-a))| ≤ |frequency*(x-a)| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hx] at sine
  have hxsmall : |Real.sin (frequency*(x-a))| ≤ frequency*ρ :=
    sine.trans (mul_le_mul_of_nonneg_left (by linarith) hω.le)
  have cost := mul_le_mul lip hxsmall (abs_nonneg _) (mul_nonneg hQ (sub_nonneg.mpr xy))
  rw [← abs_mul] at cost
  have prod_low := (abs_le.mp cost).1
  have qsmall := mul_le_mul_of_nonneg_right hsize (mul_nonneg hω.le (sub_nonneg.mpr xy))
  have angle (t : ℝ) :
      unitProjection frequency (-Real.sin (frequency*a)) (Real.cos (frequency*a)) t = Real.sin (frequency*(t-a)) := by
    rw [mul_sub, Real.sin_sub]; unfold unitProjection; ring
  change _ ≤ projection _ _ _
  rw [projection_radial_chord,angle,angle]
  nlinarith only [d1,prod_low,qsmall,gain']

/-- xᵢ,yᵢ may describe an arbitrary number of portions of the arc.
Their number is absent from the estimate; only their common containing arc matters. -/
theorem short_family_mass {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    {r : ℝ → ℝ} {Q ρ a : ℝ} (positive : ∀ t, 1 ≤ r t) (hQ : 0 ≤ Q)
    (hangle : frequency*ρ ≤ 1/2) (hsize : Q*ρ ≤ 1/4)
    (contained : ∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ a+ρ)
    (lip : ∀ i ∈ s, |r (y i)-r (x i)| ≤ Q*(y i-x i)) :
    (frequency/4) * (∑ i ∈ s, (y i-x i)) ≤
      2*‖∑ i ∈ s, (radial frequency r (y i)-radial frequency r (x i))‖ := by
  have rows (i : ι) (hi : i ∈ s) := short_positive_chord (positive (y i)) hQ hangle hsize
    (contained i hi).1 (contained i hi).2.1 (contained i hi).2.2 (lip i hi)
  rw [Finset.mul_sum]
  refine (sum_le_sum rows).trans ?_
  rw [← map_sum]
  exact (le_abs_self _).trans (tangential_norm a _)

/-- Light side of a nearly full parent. The two missing quantities are joined
below to a sum of actual omitted chords, so the estimate is independent of the
number of fragments left in this intersection. -/
theorem light_fork {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    {r : ℝ → ℝ} (positive : ∀ t, 1 ≤ r t) (period : Function.Periodic r 1)
    {Q ρ a b T L E : ℝ} (hQ : 0 ≤ Q)
    (hangle : frequency*ρ ≤ 1/2) (hsize : Q*ρ ≤ 1/4) (hρ : ρ < 1/4)
    (time : T ≤ 1/4) (cost : E+L*T ≤ 2*ρ) (ab : a ≤ b)
    (contained : ∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b)
    (lip : ∀ i ∈ s, |r (y i)-r (x i)| ≤ Q*(y i-x i))
    (missing : b-a - (∑ i ∈ s, (y i-x i)) ≤ T)
    (light : (∑ i ∈ s, (y i-x i)) ≤ 1/2)
    (small : ‖∑ i ∈ s, (radial frequency r (y i)-radial frequency r (x i))‖ ≤ E)
    (deficit : ‖(radial frequency r b-radial frequency r a) -
      ∑ i ∈ s, (radial frequency r (y i)-radial frequency r (x i))‖ ≤ L*T) :
    (frequency/4) * (∑ i ∈ s, (y i-x i)) ≤
      2*‖∑ i ∈ s, (radial frequency r (y i)-radial frequency r (x i))‖ := by
  let z := ∑ i ∈ s, (radial frequency r (y i)-radial frequency r (x i))
  have span : b-a ≤ 3/4 := by linarith
  have chord := circular_chord_lower positive period ab (by linarith)
  have up := norm_add_le ((radial frequency r b-radial frequency r a)-z) z
  rw [sub_add_cancel] at up
  have near : min (b-a) (1-(b-a)) ≤ ρ := by dsimp [z] at up; linarith
  have short : b-a ≤ ρ := by
    rcases min_le_iff.mp near with yes | no
    · exact yes
    · linarith
  exact short_family_mass s x y positive hQ hangle hsize
    (fun i hi => ⟨(contained i hi).1,(contained i hi).2.1,by linarith [(contained i hi).2.2]⟩) lip

#print axioms circular_chord_lower
#print axioms light_fork

end Marsh.RadialFork
