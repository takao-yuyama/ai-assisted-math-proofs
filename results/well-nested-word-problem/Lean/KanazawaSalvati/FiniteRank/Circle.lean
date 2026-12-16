import KanazawaSalvati.RankThree.ForkBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The radial family on the same time interval as the digitization theorem.
The norm on the Lean plane is the maximum of the two coordinate norms. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set Real

noncomputable def ω : ℝ := 2 * π / 7

theorem omega_pos : 0 < ω := by unfold ω; positivity
theorem omega_le : ω ≤ 2 := by unfold ω; linarith [pi_lt_four]
theorem omega_period : ω * 7 = 2 * π := by unfold ω; ring

noncomputable def circle (t : ℝ) : Plane := (cos (ω*t), sin (ω*t))
noncomputable def radial (F : ℝ → ℝ) (t : ℝ) : Plane := (1+F t) • circle t
noncomputable def ripple (F : ℝ → ℝ) (t : ℝ) : Plane := F t • circle t

theorem continuous_circle : Continuous circle := by unfold circle; fun_prop
theorem circle_closed : circle 0 = circle 7 := by simp [circle,omega_period]

theorem circle_bound (x : ℝ) : ‖circle x‖ ≤ 1 := by
  change max |cos (ω*x)| |sin (ω*x)| ≤ 1
  exact max_le (abs_cos_le_one _) (abs_sin_le_one _)

theorem circle_lower (x : ℝ) : 1/2 ≤ ‖circle x‖ := by
  change 1/2 ≤ max |cos (ω*x)| |sin (ω*x)|
  by_contra! h
  obtain ⟨hc,hs⟩ := max_lt_iff.mp h
  nlinarith [sq_abs (cos (ω*x)),sq_abs (sin (ω*x)),sin_sq_add_cos_sq (ω*x),
    mul_self_lt_mul_self (abs_nonneg _) hc, mul_self_lt_mul_self (abs_nonneg _) hs]

theorem circle_lip (x y : ℝ) : ‖circle x-circle y‖ ≤ 2*|x-y| := by
  change max |cos (ω*x)-cos (ω*y)| |sin (ω*x)-sin (ω*y)| ≤ _
  refine (max_le (abs_cos_sub_cos_le _ _) (abs_sin_sub_sin_le _ _)).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg omega_pos.le]
  exact mul_le_mul_of_nonneg_right omega_le (abs_nonneg _)

theorem circle_simple {a b : ℝ} (h : a < b) (hl : b-a < 7) : circle a ≠ circle b := by
  intro he
  have hc : cos (ω*a) = cos (ω*b) := congrArg Prod.fst he
  have hs : sin (ω*a) = sin (ω*b) := congrArg Prod.snd he
  have heq : cos (ω*b-ω*a) = 1 := by
    rw [cos_sub,hc,hs]
    nlinarith [sin_sq_add_cos_sq (ω*b)]
  have hp : 0 < ω*(b-a) := mul_pos omega_pos (sub_pos.mpr h)
  have hu := mul_lt_mul_of_pos_left hl omega_pos
  rw [mul_sub,omega_period] at hu
  rw [mul_sub] at hp
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hu).mp heq
  linarith

structure Band (Q A : ℝ) (F : ℝ → ℝ) : Prop where
  lip : ∀ x y, |F x-F y| ≤ Q*|x-y|
  zero_left : F 0 = 0
  zero_right : F 7 = 0
  nonneg : ∀ x ∈ Icc 0 7, 0 ≤ F x
  bounded : ∀ x ∈ Icc 0 7, F x ≤ A

theorem Band.zero : Band 0 0 (fun _ => 0) :=
  ⟨by simp, rfl, rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

theorem Band.add {P Q A H F G} (f : Band P A F) (g : Band Q H G) :
    Band (P+Q) (A+H) (fun x => F x + G x) := by
  refine ⟨fun x y => ?_, by simp [f.zero_left,g.zero_left], by simp [f.zero_right,g.zero_right],
    fun x hx => add_nonneg (f.nonneg x hx) (g.nonneg x hx),
    fun x hx => add_le_add (f.bounded x hx) (g.bounded x hx)⟩
  calc
    _ = |(F x-F y) + (G x-G y)| := by congr 1; abel
    _ ≤ _ := abs_add_le _ _
    _ ≤ (P+Q)*|x-y| := by rw [add_mul]; exact add_le_add (f.lip x y) (g.lip x y)

theorem Band.continuous {Q A F} (h : Band Q A F) (hQ : 0 ≤ Q) : Continuous F := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨Q,hQ⟩) ?_).continuous
  exact h.lip

theorem Band.continuous_radial {Q A F} (h : Band Q A F) (hQ : 0 ≤ Q) : Continuous (radial F) :=
  (continuous_const.add (h.continuous hQ)).smul continuous_circle

theorem Band.closed {Q A F} (h : Band Q A F) : radial F 0 = radial F 7 := by
  simp only [radial,h.zero_left,h.zero_right,circle_closed]

theorem ripple_lip {F : ℝ → ℝ} {K A x y : ℝ}
    (hxy : |F x-F y| ≤ K*|x-y|) (hy : |F y| ≤ A) :
    ‖ripple F x-ripple F y‖ ≤ (K+2*A)*|x-y| := by
  have he : ripple F x-ripple F y = (F x-F y) • circle x + F y • (circle x-circle y) := by
    unfold ripple; module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left (circle_bound x) (abs_nonneg (F x-F y))
  have h₂ := mul_le_mul hy (circle_lip x y) (norm_nonneg _) ((abs_nonneg _).trans hy)
  nlinarith only [h₁,hxy,h₂]

theorem Band.radial_lip {Q A F x y} (h : Band Q A F) (hy : y ∈ Icc 0 7) :
    ‖radial F x-radial F y‖ ≤ (Q+2*(1+A))*|x-y| := by
  apply ripple_lip (F := fun x => 1+F x)
  · simpa using h.lip x y
  · rw [abs_of_nonneg (by linarith [h.nonneg y hy])]
    linarith [h.bounded y hy]

noncomputable def tangent (a : ℝ) : Plane →+ ℝ where
  toFun p := cos (ω*a)*p.2 - sin (ω*a)*p.1
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; ring

theorem tangent_smul (a k : ℝ) (p : Plane) : tangent a (k • p) = k * tangent a p := by
  change cos _ * (k*p.2) - sin _ * (k*p.1) = k*(cos _*p.2-sin _*p.1)
  ring

theorem tangent_bound (a : ℝ) (p : Plane) : tangent a p ≤ 2*‖p‖ := by
  have h₁ := (abs_mul (cos (ω*a)) p.2).le.trans
    (mul_le_mul (abs_cos_le_one _) (show |p.2| ≤ ‖p‖ from le_max_right _ _) (abs_nonneg _) zero_le_one)
  have h₂ := (abs_mul (sin (ω*a)) p.1).le.trans
    (mul_le_mul (abs_sin_le_one _) (show |p.1| ≤ ‖p‖ from le_max_left _ _) (abs_nonneg _) zero_le_one)
  change cos _*p.2-sin _*p.1 ≤ _
  linarith [le_abs_self (cos (ω*a)*p.2),neg_le_abs (sin (ω*a)*p.1)]

theorem tangent_circle (a t : ℝ) : tangent a (circle t) = sin (ω*(t-a)) := by
  change cos _*sin _-sin _*cos _ = _
  rw [mul_sub,sin_sub]
  ring

theorem tangent_wrap : tangent 7 = tangent 0 := by ext p; simp [tangent,omega_period]

theorem tangent_gain {Q A ρ F a s t} (h : Band Q A F) (hQ : 0 ≤ Q)
    (hρ : ω*ρ ≤ 1/2) (hqρ : Q*ρ ≤ 1/4)
    (ht : t ∈ Icc 0 7) (hs : |s-a| ≤ ρ) (ht' : |t-a| ≤ ρ) (hst : s ≤ t) :
    ω/4*(t-s) ≤ tangent a (radial F t-radial F s) := by
  rw [map_sub,radial,radial,tangent_smul,tangent_smul,tangent_circle,tangent_circle]
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hst a) omega_pos
  obtain ⟨c,hc,hder⟩ := exists_deriv_eq_slope sin hlt continuous_sin.continuousOn
    differentiable_sin.differentiableOn
  rw [Real.deriv_sin,eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hder
  have hsmall (x : ℝ) (hx : |x-a| ≤ ρ) : |ω*(x-a)| ≤ ω*ρ := by
    rw [abs_mul,abs_of_nonneg omega_pos.le]; exact mul_le_mul_of_nonneg_left hx omega_pos.le
  have hcos : 1/2 ≤ cos c := by
    have ha := abs_le.mp (hsmall s hs)
    have hb := abs_le.mp (hsmall t ht')
    have hh := abs_cos_sub_cos_le c 0
    rw [cos_zero,sub_zero] at hh
    have hc' : |c| ≤ 1/2 := abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
    linarith [(abs_le.mp (hh.trans hc')).1]
  have hdiff : ω/2*(t-s) ≤ sin (ω*(t-a))-sin (ω*(s-a)) := by
    nlinarith only [hder,mul_le_mul_of_nonneg_right hcos (sub_nonneg.mpr hlt.le)]
  have hsine := abs_sin_sub_sin_le (ω*(s-a)) 0
  rw [sin_zero,sub_zero,sub_zero] at hsine
  have hf := h.lip t s
  rw [abs_of_nonneg (sub_nonneg.mpr hst.le)] at hf
  have hprod := mul_le_mul hf (hsine.trans (hsmall s hs)) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hprod
  have hmul := mul_nonneg (h.nonneg t ht)
    ((mul_nonneg (by linarith [omega_pos] : 0 ≤ ω/2) (sub_nonneg.mpr hst.le)).trans hdiff)
  have hfinal := mul_le_mul_of_nonneg_right hqρ (mul_nonneg omega_pos.le (sub_nonneg.mpr hst.le))
  nlinarith only [hdiff,hmul,hprod,neg_le_abs ((F t-F s)*sin (ω*(s-a))),hfinal]

end WellNestedWordProblem.MCFG.FiniteRank
