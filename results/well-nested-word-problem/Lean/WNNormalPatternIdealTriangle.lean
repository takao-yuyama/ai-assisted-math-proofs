import WNNormalPatternIdealLimits
import Mathlib.Topology.UnitInterval

/-! The three sides of the ideal triangle with corners zero, one, and
infinity. An edge coordinate in the closed interval distinguishes the
two ideal limits of its open side. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Filter Set
open scoped UpperHalfPlane Topology MatrixGroups

noncomputable section

inductive Corner
  | zero | one | infinity
  deriving DecidableEq

inductive Side
  | semicircle
  | vertical (right : Bool)
  deriving DecidableEq

def Side.first : Side → Corner
  | .semicircle | .vertical false => .zero
  | .vertical true => .one

def Side.last : Side → Corner
  | .semicircle => .one
  | .vertical _ => .infinity

def Corner.ideal : Corner → Option ℂ
  | .zero => some 0
  | .one => some 1
  | .infinity => none

private def denominator (t : ℝ) : ℝ := t^2 + (1-t)^2

private theorem denominator_pos (t : ℝ) : 0 < denominator t := by
  by_cases zero : t = 0
  · norm_num [denominator, zero]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero zero) (sq_nonneg _)

private def circlePoint (t : ℝ) : ℂ := ⟨t^2 / denominator t, t*(1-t) / denominator t⟩

private def verticalPoint (right : Bool) (t : ℝ) : ℂ := ⟨if right then 1 else 0, t/(1-t)⟩

def Side.point (s : Side) (t : Ioo (0 : ℝ) 1) : ℍ :=
  match s with
  | .semicircle =>
    ⟨circlePoint (t : ℝ), div_pos (mul_pos t.property.1 (sub_pos.mpr t.property.2)) (denominator_pos _)⟩
  | .vertical b => ⟨verticalPoint b (t : ℝ), div_pos t.property.1 (sub_pos.mpr t.property.2)⟩

def HasLimit {ι : Type*} (l : Filter ι) (p : ι → ℍ) : Option ℂ → Prop
  | some c => Tendsto (fun i => (p i : ℂ)) l (𝓝 c)
  | none => Tendsto (fun i => (p i).im) l atTop

private theorem im_tendsto {ι : Type*} {l : Filter ι} {p : ι → ℍ} {c : ℂ}
    (h : Tendsto (fun i => (p i : ℂ)) l (𝓝 c)) :
    Tendsto (fun i => (p i).im) l (𝓝 c.im) :=
  Complex.continuous_im.continuousAt.tendsto.comp h

theorem hasLimit_unique {ι : Type*} {l : Filter ι} [NeBot l] {p : ι → ℍ}
    {a b : Option ℂ} (ha : HasLimit l p a) (hb : HasLimit l p b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (not_tendsto_atTop_of_tendsto_nhds (im_tendsto hb) ha).elim
  | some a =>
    cases b with
    | none => exact (not_tendsto_atTop_of_tendsto_nhds (im_tendsto ha) hb).elim
    | some b => exact congrArg some (tendsto_nhds_unique ha hb)

theorem Corner.hasLimit_of_bounded_distance {ι : Type*} {l : Filter ι} {p q : ι → ℍ}
    (c : Corner) (source : HasLimit l p c.ideal) {M : ℝ}
    (bound : ∀ᶠ i in l, dist (p i) (q i) ≤ M) :
    HasLimit l q c.ideal := by
  cases c with
  | zero => exact IdealLimits.tendsto_real_boundary_of_dist_le (by simp) source bound
  | one => exact IdealLimits.tendsto_real_boundary_of_dist_le (by simp) source bound
  | infinity => exact IdealLimits.tendsto_im_atTop_of_dist_le source bound

def Side.AtCorner (s : Side) (t : unitInterval) (c : Corner) : Prop :=
  ((t : ℝ) = 0 ∧ c = s.first) ∨ ((t : ℝ) = 1 ∧ c = s.last)

private def Side.limit (s : Side) (t : unitInterval) : Option ℂ :=
  match s with
  | .semicircle => some (circlePoint (t : ℝ))
  | .vertical b => if (t : ℝ) = 1 then none else some (verticalPoint b (t : ℝ))

private theorem semicircle_eq_zero_iff (t : ℝ) : circlePoint t = 0 ↔ t = 0 := by
  constructor
  · intro eq
    have re : t^2 / denominator t = 0 := congrArg Complex.re eq
    have square := (div_eq_iff (denominator_pos t).ne').mp re
    simp only [zero_mul] at square
    exact (mul_eq_zero.mp (by simpa only [pow_two] using square)).elim id id
  · rintro rfl
    apply Complex.ext <;> norm_num [circlePoint, denominator]

private theorem semicircle_eq_one_iff (t : ℝ) : circlePoint t = 1 ↔ t = 1 := by
  constructor
  · intro eq
    have re : t^2 / denominator t = 1 := congrArg Complex.re eq
    have square := (div_eq_iff (denominator_pos t).ne').mp re
    have eq' : t^2 = t^2 + (1-t)^2 := by simpa only [one_mul, denominator] using square
    have other : (1-t)*(1-t) = 0 := by linarith only [eq', pow_two (1-t)]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp other).elim id id)).symm
  · rintro rfl
    apply Complex.ext <;> norm_num [circlePoint, denominator]

private theorem vertical_eq_real_iff (b : Bool) {t : ℝ} (notOne : t ≠ 1) (c : ℝ) :
    verticalPoint b t = (c : ℂ) ↔ t = 0 ∧ (if b then 1 else 0 : ℝ) = c := by
  constructor
  · intro eq
    have im : t/(1-t) = 0 := congrArg Complex.im eq
    have numerator := (div_eq_iff (sub_ne_zero.mpr notOne.symm)).mp im
    exact ⟨by simpa only [zero_mul] using numerator, congrArg Complex.re eq⟩
  · rintro ⟨rfl, re⟩
    apply Complex.ext
    · exact re
    · simp [verticalPoint]

private theorem Side.limit_eq_ideal_iff (s : Side) (t : unitInterval) (c : Corner) :
    s.limit t = c.ideal ↔ s.AtCorner t c := by
  cases s with
  | semicircle =>
    cases c <;> simp [Side.limit, Corner.ideal, Side.AtCorner, Side.first, Side.last,
      semicircle_eq_zero_iff, semicircle_eq_one_iff]
  | vertical b =>
    by_cases one : (t : ℝ) = 1
    · cases b <;> cases c <;> simp [Side.limit, Corner.ideal, Side.AtCorner, Side.first, Side.last, one]
    · have hz := vertical_eq_real_iff b one 0
      have ho := vertical_eq_real_iff b one 1
      rw [Complex.ofReal_zero] at hz
      rw [Complex.ofReal_one] at ho
      cases b <;> cases c <;>
        simp [Side.limit, Corner.ideal, Side.AtCorner, Side.first, Side.last, one, hz, ho]

private theorem height_atTop {ι : Type*} {l : Filter ι} {p : ι → Ioo (0 : ℝ) 1}
    (near : Tendsto (fun i => (p i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i => (p i : ℝ)/(1-(p i : ℝ))) l atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  let b := max r 0
  have hb : 0 ≤ b := le_max_right _ _
  have denominator : 0 < b+1 := by linarith
  have below : b/(b+1) < 1 := (div_lt_iff₀ denominator).mpr (by linarith)
  filter_upwards [(tendsto_order.mp near).1 _ below] with i hi
  have bound := (div_lt_iff₀ denominator).mp hi
  exact (le_max_left r 0).trans ((le_div_iff₀ (sub_pos.mpr (p i).property.2)).mpr (by nlinarith))

private theorem continuousAt_mk {x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t => (⟨f t,g t⟩ : ℂ)) x := by
  have eq : (fun t => (⟨f t,g t⟩ : ℂ)) = fun t => ((f t : ℝ) : ℂ) + ((g t : ℝ) : ℂ) * Complex.I := by
    funext t
    exact (Complex.re_add_im (⟨f t,g t⟩ : ℂ)).symm
  rw [eq]
  exact (Complex.continuous_ofReal.continuousAt.comp hf).add
    ((Complex.continuous_ofReal.continuousAt.comp hg).mul continuousAt_const)

private theorem continuous_circlePoint : Continuous circlePoint := by
  have dn : Continuous denominator := by unfold denominator; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  exact continuousAt_mk ((continuous_id.pow 2).continuousAt.div dn.continuousAt (denominator_pos x).ne')
    ((continuous_id.mul (continuous_const.sub continuous_id)).continuousAt.div dn.continuousAt
      (denominator_pos x).ne')

private theorem continuousAt_verticalPoint (b : Bool) {t : ℝ} (ne : t ≠ 1) :
    ContinuousAt (verticalPoint b) t :=
  continuousAt_mk continuousAt_const
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr ne.symm))

private theorem Side.hasLimit {ι : Type*} {l : Filter ι} (s : Side) (p : ι → Ioo (0 : ℝ) 1)
    (t : unitInterval) (near : Tendsto (fun i => (p i : ℝ)) l (𝓝 (t : ℝ))) :
    HasLimit l (fun i => s.point (p i)) (s.limit t) := by
  cases s with
  | semicircle => exact continuous_circlePoint.continuousAt.tendsto.comp near
  | vertical b =>
    by_cases eq : (t : ℝ) = 1
    · rw [Side.limit, ite_eq_left eq]
      exact height_atTop (by simpa only [eq] using near)
    · rw [Side.limit, ite_eq_right eq]
      exact (continuousAt_verticalPoint b eq).tendsto.comp near

/-- In a side chart, the two endpoints in the compactified coordinate
are exactly the sequences approaching the corresponding ideal corners. -/
theorem Side.atCorner_iff_hasLimit {ι : Type*} {l : Filter ι} [NeBot l] (s : Side)
    (p : ι → Ioo (0 : ℝ) 1) (t : unitInterval)
    (near : Tendsto (fun i => (p i : ℝ)) l (𝓝 (t : ℝ))) (c : Corner) :
    s.AtCorner t c ↔ HasLimit l (fun i => s.point (p i)) c.ideal := by
  rw [← s.limit_eq_ideal_iff t c]
  exact ⟨fun h => h ▸ s.hasLimit p t near, fun h => hasLimit_unique (s.hasLimit p t near) h⟩

theorem Side.continuous_point (s : Side) : Continuous s.point := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  cases s with
  | semicircle => exact continuous_circlePoint.comp continuous_subtype_val
  | vertical b =>
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (continuousAt_verticalPoint b (ne_of_lt t.property.2)).comp continuous_subtype_val.continuousAt

/-- Arclength coordinate on an open side, with zero at its chosen midpoint. -/
def sideCoordinate (t : Ioo (0 : ℝ) 1) : ℝ := Real.log ((t : ℝ)/(1-(t : ℝ)))

private theorem vertical_dist (b : Bool) (t u : Ioo (0 : ℝ) 1) :
    dist ((Side.vertical b).point t) ((Side.vertical b).point u) =
      dist (sideCoordinate t) (sideCoordinate u) :=
  UpperHalfPlane.dist_of_re_eq rfl

private def realInversion : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S

private theorem realInversion_smul (z : ℍ) : realInversion • z = ModularGroup.S • z := by
  apply UpperHalfPlane.ext_iff.mpr
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

private def circleChart (z : ℍ) : ℍ := (1 : ℝ) +ᵥ (realInversion • ((1 : ℝ) +ᵥ z))

private theorem isometry_circleChart : Isometry circleChart :=
  (UpperHalfPlane.isometry_real_vadd 1).comp
    ((isometry_smul ℍ realInversion).comp (UpperHalfPlane.isometry_real_vadd 1))

private theorem semicircle_eq_chart (t : Ioo (0 : ℝ) 1) :
    Side.semicircle.point t = circleChart ((Side.vertical false).point t) := by
  apply UpperHalfPlane.ext_iff.mpr
  rw [circleChart, UpperHalfPlane.coe_vadd, realInversion_smul, UpperHalfPlane.modular_S_smul]
  let y := (t : ℝ)/(1-(t : ℝ))
  have shifted : ((↑((1 : ℝ) +ᵥ (Side.vertical false).point t) : ℂ)) = ⟨1,y⟩ := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd, Side.point, verticalPoint, y]
  change circlePoint (t : ℝ) = ↑(1 : ℝ) + (-(↑((1 : ℝ) +ᵥ (Side.vertical false).point t) : ℂ))⁻¹
  rw [shifted, inv_neg]
  have ne : 1-(t : ℝ) ≠ 0 := (sub_pos.mpr t.property.2).ne'
  apply Complex.ext
  · change (t : ℝ)^2 / denominator t = (↑(1 : ℝ) + -((⟨1,y⟩ : ℂ)⁻¹)).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.inv_re, Complex.normSq_apply,
      one_mul]
    dsimp only [y, denominator]
    field_simp [ne]
    ring
  · change (t : ℝ)*(1-(t : ℝ)) / denominator t = (↑(1 : ℝ) + -((⟨1,y⟩ : ℂ)⁻¹)).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.inv_im, Complex.normSq_apply,
      one_mul, neg_div, neg_neg, zero_add]
    dsimp only [y, denominator]
    field_simp [ne]
    ring

theorem Side.dist_point_eq (s : Side) (t u : Ioo (0 : ℝ) 1) :
    dist (s.point t) (s.point u) = dist (sideCoordinate t) (sideCoordinate u) := by
  cases s with
  | semicircle =>
    rw [semicircle_eq_chart, semicircle_eq_chart, isometry_circleChart.dist_eq, vertical_dist]
  | vertical b => exact vertical_dist b t u

structure DirectedSide where
  side : Side
  reversed : Bool

namespace DirectedSide

def first (s : DirectedSide) : Corner := if s.reversed then s.side.last else s.side.first

def last (s : DirectedSide) : Corner := if s.reversed then s.side.first else s.side.last

/-- Direct the side between two different corners in the prescribed order. -/
def between : (c d : Corner) → c ≠ d → DirectedSide
  | .zero, .one, _ => ⟨.semicircle, false⟩
  | .one, .zero, _ => ⟨.semicircle, true⟩
  | .zero, .infinity, _ => ⟨.vertical false, false⟩
  | .infinity, .zero, _ => ⟨.vertical false, true⟩
  | .one, .infinity, _ => ⟨.vertical true, false⟩
  | .infinity, .one, _ => ⟨.vertical true, true⟩
  | .zero, .zero, h | .one, .one, h | .infinity, .infinity, h => (h rfl).elim

@[simp] theorem between_first {c d : Corner} (ne : c ≠ d) : (between c d ne).first = c := by
  cases c <;> cases d <;> first | rfl | exact (ne rfl).elim

@[simp] theorem between_last {c d : Corner} (ne : c ≠ d) : (between c d ne).last = d := by
  cases c <;> cases d <;> first | rfl | exact (ne rfl).elim

private def mirror (t : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  ⟨1-(t : ℝ),sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩

private theorem sideCoordinate_mirror (t : Ioo (0 : ℝ) 1) :
    sideCoordinate (mirror t) = -sideCoordinate t := by
  change Real.log ((1-(t : ℝ))/(1-(1-(t : ℝ)))) = -Real.log ((t : ℝ)/(1-(t : ℝ)))
  rw [show 1-(1-(t : ℝ)) = (t : ℝ) by ring, ← inv_div, Real.log_inv]

def point (s : DirectedSide) (t : Ioo (0 : ℝ) 1) : ℍ :=
  s.side.point (if s.reversed then mirror t else t)

/-- Reparametrize an open side starting at its other endpoint. -/
def reversePosition (t : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 := mirror t

@[simp] theorem reversePosition_val (t : Ioo (0 : ℝ) 1) :
    (reversePosition t).val = 1-t.val := rfl

@[simp] theorem reversePosition_reversePosition (t : Ioo (0 : ℝ) 1) :
    reversePosition (reversePosition t) = t := by
  apply Subtype.ext
  simp

theorem reversePosition_le_reversePosition_iff (t u : Ioo (0 : ℝ) 1) :
    reversePosition t ≤ reversePosition u ↔ u ≤ t := by
  change 1-t.val ≤ 1-u.val ↔ u.val ≤ t.val
  constructor <;> intro h <;> linarith

theorem reversePosition_lt_reversePosition_iff (t u : Ioo (0 : ℝ) 1) :
    reversePosition t < reversePosition u ↔ u < t := by
  change 1-t.val < 1-u.val ↔ u.val < t.val
  constructor <;> intro h <;> linarith

theorem between_point_reversePosition {c d : Corner} (ne : c ≠ d) (t : Ioo (0 : ℝ) 1) :
    (between c d ne).point (reversePosition t) = (between d c ne.symm).point t := by
  have twice : mirror (mirror t) = t := reversePosition_reversePosition t
  cases c <;> cases d <;> first | exact (ne rfl).elim | rfl |
    simp [between,point,reversePosition,twice]

theorem continuous_point (s : DirectedSide) : Continuous s.point := by
  apply s.side.continuous_point.comp
  by_cases flip : s.reversed = true
  · simp only [flip, ite_true]
    exact (continuous_const.sub continuous_subtype_val).subtype_mk (fun t => (mirror t).property)
  · simp only [ite_eq_right flip]
    exact continuous_id

/-- Reversing a side is an isometry in the common edge coordinate. -/
theorem dist_point_eq (s : DirectedSide) (t u : Ioo (0 : ℝ) 1) :
    dist (s.point t) (s.point u) = dist (sideCoordinate t) (sideCoordinate u) := by
  by_cases h : s.reversed = true
  · rw [point, point, ite_eq_left h, ite_eq_left h, s.side.dist_point_eq,
      sideCoordinate_mirror, sideCoordinate_mirror, dist_neg_neg]
  · rw [point, point, ite_eq_right h, ite_eq_right h, s.side.dist_point_eq]

def AtCorner (s : DirectedSide) (t : unitInterval) (c : Corner) : Prop :=
  ((t : ℝ) = 0 ∧ c = s.first) ∨ ((t : ℝ) = 1 ∧ c = s.last)

theorem atCorner_iff_hasLimit {ι : Type*} {l : Filter ι} [NeBot l] (s : DirectedSide)
    (p : ι → Ioo (0 : ℝ) 1) (t : unitInterval)
    (near : Tendsto (fun i => (p i : ℝ)) l (𝓝 (t : ℝ))) (c : Corner) :
    s.AtCorner t c ↔ HasLimit l (fun i => s.point (p i)) c.ideal := by
  obtain ⟨side, reversed⟩ := s
  cases reversed with
  | false => exact side.atCorner_iff_hasLimit p t near c
  | true =>
    have reflected : Tendsto (fun i => (mirror (p i) : ℝ)) l (𝓝 (unitInterval.symm t : ℝ)) :=
      tendsto_const_nhds.sub near
    have flip : side.AtCorner (unitInterval.symm t) c ↔ (DirectedSide.mk side true).AtCorner t c := by
      change (1-(t : ℝ) = 0 ∧ c = side.first) ∨ (1-(t : ℝ) = 1 ∧ c = side.last) ↔ _
      have zero : 1-(t : ℝ) = 0 ↔ (t : ℝ) = 1 := by constructor <;> intro h <;> linarith
      have one : 1-(t : ℝ) = 1 ↔ (t : ℝ) = 0 := by constructor <;> intro h <;> linarith
      rw [zero, one, or_comm]
      rfl
    exact flip.symm.trans (side.atCorner_iff_hasLimit (fun i => mirror (p i))
      (unitInterval.symm t) reflected c)

/-- Bounded side-to-side distance propagates an ideal corner across one arc. -/
theorem atCorner_of_dist_le {ι : Type*} {l : Filter ι} [NeBot l] {s u : DirectedSide}
    {p q : ι → Ioo (0 : ℝ) 1} {t w : unitInterval} {c : Corner} {M : ℝ}
    (hp : Tendsto (fun i => (p i : ℝ)) l (𝓝 (t : ℝ)))
    (hq : Tendsto (fun i => (q i : ℝ)) l (𝓝 (w : ℝ)))
    (starts : s.AtCorner t c) (bound : ∀ᶠ i in l, dist (s.point (p i)) (u.point (q i)) ≤ M) :
    u.AtCorner w c :=
  (u.atCorner_iff_hasLimit q w hq c).mpr
    (c.hasLimit_of_bounded_distance ((s.atCorner_iff_hasLimit p t hp c).mp starts) bound)

end DirectedSide

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
