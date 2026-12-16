import WNNormalPatternIdealTriangle
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Normalizing any directed side of the ideal triangle without
changing the arclength coordinates on its three sides. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Set
open scoped UpperHalfPlane MatrixGroups

noncomputable section

private def rotationMatrix : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S

def rotate (z : ℍ) : ℍ := rotationMatrix • ((-1 : ℝ) +ᵥ z)

theorem isometry_rotate : Isometry rotate :=
  (isometry_smul ℍ rotationMatrix).comp (UpperHalfPlane.isometry_real_vadd (-1))

private theorem rotate_coe (z : ℍ) : (rotate z : ℂ) = -((z : ℂ) - 1)⁻¹ := by
  let w := (-1 : ℝ) +ᵥ z
  have actions : rotationMatrix • w = ModularGroup.S • w := by
    apply UpperHalfPlane.ext_iff.mpr
    rw [UpperHalfPlane.coe_specialLinearGroup_apply,UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl
  change ((rotationMatrix • w : ℍ) : ℂ) = _
  rw [actions,UpperHalfPlane.modular_S_smul]
  change (-(w : ℂ))⁻¹ = _
  have coordinate : (w : ℂ) = (z : ℂ) - 1 := by
    rw [UpperHalfPlane.coe_vadd,sub_eq_neg_add]
    push_cast
    rfl
  rw [coordinate,inv_neg]

def Corner.rotate : Corner → Corner
  | .zero => .one
  | .one => .infinity
  | .infinity => .zero

theorem Corner.rotate_injective : Function.Injective Corner.rotate := by
  intro c d e
  cases c <;> cases d <;> first | rfl | contradiction

private def height (t : Ioo (0 : ℝ) 1) : ℝ := t.val / (1 - t.val)

private theorem height_pos (t : Ioo (0 : ℝ) 1) : 0 < height t :=
  div_pos t.property.1 (sub_pos.mpr t.property.2)

private theorem height_reverse (t : Ioo (0 : ℝ) 1) :
    height (DirectedSide.reversePosition t) = (height t)⁻¹ := by
  change (1-t.val) / (1-(1-t.val)) = (t.val / (1-t.val))⁻¹
  rw [show 1-(1-t.val)=t.val by ring,inv_div]

private theorem circle_coe (t : Ioo (0 : ℝ) 1) :
    (Side.semicircle.point t : ℂ) =
      ⟨height t ^ 2 / (1 + height t ^ 2),height t / (1 + height t ^ 2)⟩ := by
  change (⟨t.val ^ 2 / (t.val ^ 2 + (1-t.val)^2),
    t.val * (1-t.val) / (t.val ^ 2 + (1-t.val)^2)⟩ : ℂ) = _
  have den := (add_pos_of_pos_of_nonneg (sq_pos_of_pos t.property.1) (sq_nonneg (1-t.val))).ne'
  have plus : 1 + height t ^ 2 ≠ 0 := by positivity
  have rest := (sub_pos.mpr t.property.2).ne'
  apply Complex.ext
  · change t.val ^ 2 / _ = height t ^ 2 / _
    field_simp [den,plus]
    unfold height
    field_simp [rest]
    ring
  · change t.val * (1-t.val) / _ = height t / _
    field_simp [den,plus]
    unfold height
    field_simp [rest]
    ring

private theorem rotate_vertical_left (t : Ioo (0 : ℝ) 1) :
    rotate ((Side.vertical false).point t) = Side.semicircle.point (DirectedSide.reversePosition t) := by
  apply UpperHalfPlane.ext_iff.mpr
  rw [rotate_coe,circle_coe,height_reverse]
  change -((⟨0,height t⟩ : ℂ) - 1)⁻¹ = _
  have hn := (height_pos t).ne'
  have hp : 1 + (height t)⁻¹ ^ 2 ≠ 0 := by positivity
  have hq : 1 + height t ^ 2 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.neg_re,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,zero_sub,sub_zero]
    field_simp [hn,hp,hq]
    ring
  · simp only [Complex.neg_im,Complex.inv_im,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,zero_sub,sub_zero,neg_div,neg_neg]
    field_simp [hn,hp,hq]
    ring

private theorem rotate_vertical_right (t : Ioo (0 : ℝ) 1) :
    rotate ((Side.vertical true).point t) = (Side.vertical false).point (DirectedSide.reversePosition t) := by
  apply UpperHalfPlane.ext_iff.mpr
  rw [rotate_coe]
  change -((⟨1,height t⟩ : ℂ) - 1)⁻¹ = ⟨0,height (DirectedSide.reversePosition t)⟩
  rw [height_reverse]
  apply Complex.ext
  · simp [Complex.inv_re,Complex.normSq_apply]
  · simp only [Complex.neg_im,Complex.inv_im,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_self,sub_zero,zero_mul,zero_add,neg_div,neg_neg]
    field_simp [(height_pos t).ne']

private theorem rotate_semicircle (t : Ioo (0 : ℝ) 1) :
    rotate (Side.semicircle.point t) = (Side.vertical true).point t := by
  apply UpperHalfPlane.ext_iff.mpr
  rw [rotate_coe,circle_coe]
  change -((⟨height t ^ 2 / (1 + height t ^ 2),height t / (1 + height t ^ 2)⟩ : ℂ) - 1)⁻¹ = ⟨1,height t⟩
  have den : 1 + height t ^ 2 ≠ 0 := by positivity
  have h : height t ^ 2 / (1+height t^2) - 1 = -1 / (1+height t^2) := by
    field_simp [den]
    ring
  have norm : (-1 / (1 + height t ^ 2)) * (-1 / (1 + height t ^ 2)) +
      (height t / (1 + height t ^ 2)) * (height t / (1 + height t ^ 2)) =
      (1 + height t ^ 2)⁻¹ := by
    field_simp [den]
  apply Complex.ext
  · simp only [Complex.neg_re,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero,h,norm]
    field_simp [den]
  · simp only [Complex.neg_im,Complex.inv_im,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero,h,norm]
    field_simp [den]

theorem rotate_directed_point {u v : Corner} (ne : u ≠ v) (t : Ioo (0 : ℝ) 1) :
    rotate ((DirectedSide.between u v ne).point t) =
      (DirectedSide.between u.rotate v.rotate (fun equal => ne (Corner.rotate_injective equal))).point t := by
  cases u <;> cases v <;> try exact (ne rfl).elim
  all_goals
    simp only [Corner.rotate,DirectedSide.between,DirectedSide.point,Bool.false_eq_true, ↓reduceIte]
  · exact rotate_semicircle t
  · exact rotate_vertical_left t
  · exact rotate_semicircle (DirectedSide.reversePosition t)
  · exact rotate_vertical_right t
  · change rotate ((Side.vertical false).point (DirectedSide.reversePosition t)) = Side.semicircle.point t
    simpa only [DirectedSide.reversePosition_reversePosition] using
      rotate_vertical_left (DirectedSide.reversePosition t)
  · change rotate ((Side.vertical true).point (DirectedSide.reversePosition t)) = (Side.vertical false).point t
    simpa only [DirectedSide.reversePosition_reversePosition] using
      rotate_vertical_right (DirectedSide.reversePosition t)

def reflect (z : ℍ) : ℍ := ⟨⟨1-z.re,z.im⟩,z.im_pos⟩

theorem isometry_reflect : Isometry reflect := by
  apply Isometry.of_dist_eq
  intro z w
  have eq : Real.cosh (dist (reflect z) (reflect w)) = Real.cosh (dist z w) := by
    rw [UpperHalfPlane.cosh_dist',UpperHalfPlane.cosh_dist']
    change (((1-z.re) - (1-w.re)) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) =
      ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im)
    ring
  simpa only [Real.arcosh_cosh dist_nonneg] using congrArg Real.arcosh eq

def Corner.reflect : Corner → Corner
  | .zero => .one
  | .one => .zero
  | .infinity => .infinity

theorem Corner.reflect_injective : Function.Injective Corner.reflect := by
  intro c d e
  cases c <;> cases d <;> first | rfl | contradiction

private theorem reflect_semicircle (t : Ioo (0 : ℝ) 1) :
    reflect (Side.semicircle.point t) = Side.semicircle.point (DirectedSide.reversePosition t) := by
  apply UpperHalfPlane.ext_iff.mpr
  change (⟨1-(Side.semicircle.point t).re,(Side.semicircle.point t).im⟩ : ℂ) = _
  rw [circle_coe,height_reverse]
  have h := circle_coe t
  have hRe : (Side.semicircle.point t).re = height t ^ 2 / (1 + height t ^ 2) :=
    congrArg Complex.re h
  have hIm : (Side.semicircle.point t).im = height t / (1 + height t ^ 2) :=
    congrArg Complex.im h
  rw [hRe,hIm]
  have pos := (height_pos t).ne'
  have hp : 1 + (height t)⁻¹ ^ 2 ≠ 0 := by positivity
  have hq : 1 + height t ^ 2 ≠ 0 := by positivity
  apply Complex.ext
  · change 1-height t ^ 2 / _ = _ / _
    field_simp [pos,hp,hq]
    ring
  · change height t / _ = _ / _
    field_simp [pos,hp,hq]
    ring

private theorem reflect_vertical (b : Bool) (t : Ioo (0 : ℝ) 1) :
    reflect ((Side.vertical b).point t) = (Side.vertical (!b)).point t := by
  apply UpperHalfPlane.ext_iff.mpr
  apply Complex.ext
  · change 1-(if b then 1 else 0 : ℝ) = (if !b then 1 else 0)
    cases b <;> norm_num
  · rfl

theorem reflect_directed_point {u v : Corner} (ne : u ≠ v) (t : Ioo (0 : ℝ) 1) :
    reflect ((DirectedSide.between u v ne).point t) =
      (DirectedSide.between u.reflect v.reflect (fun equal => ne (Corner.reflect_injective equal))).point t := by
  cases u <;> cases v <;> try exact (ne rfl).elim
  all_goals simp only [Corner.reflect,DirectedSide.between,DirectedSide.point,Bool.false_eq_true, ↓reduceIte]
  · exact reflect_semicircle t
  · exact reflect_vertical false t
  · change reflect (Side.semicircle.point (DirectedSide.reversePosition t)) = Side.semicircle.point t
    simpa only [DirectedSide.reversePosition_reversePosition] using reflect_semicircle (DirectedSide.reversePosition t)
  · exact reflect_vertical true t
  · exact reflect_vertical false _
  · exact reflect_vertical true _

private def PreservesSideCoordinates (σ : Corner → Corner) (F : ℍ → ℍ)
    (injective : Function.Injective σ) : Prop :=
  ∀ ⦃u v : Corner⦄ (ne : u ≠ v) (t : Ioo (0 : ℝ) 1),
    F ((DirectedSide.between u v ne).point t) =
      (DirectedSide.between (σ u) (σ v) (fun equal => ne (injective equal))).point t

private theorem PreservesSideCoordinates.comp {σ τ : Corner → Corner} {F G : ℍ → ℍ}
    {hi : Function.Injective σ} {hj : Function.Injective τ}
    (hF : PreservesSideCoordinates σ F hi) (hG : PreservesSideCoordinates τ G hj) :
    PreservesSideCoordinates (σ ∘ τ) (F ∘ G) (hi.comp hj) := by
  intro u v ne t
  change F (G ((DirectedSide.between u v ne).point t)) = _
  rw [hG ne t,hF (fun equal => ne (hj equal)) t]
  rfl

private theorem point_congr {u v x y : Corner} (uv : u ≠ v) (xy : x ≠ y)
    (left : u = x) (right : v = y) (t : Ioo (0 : ℝ) 1) :
    (DirectedSide.between u v uv).point t = (DirectedSide.between x y xy).point t := by
  subst x
  subst y
  rfl

/-- Normalize a directed side to the left vertical side of the ideal
triangle. All three directed sides retain their arclength coordinates. -/
theorem exists_idealTriangle_normalization {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (wv : w ≠ v) :
    ∃ F : ℍ → ℍ, Isometry F ∧
      (∀ t, F ((DirectedSide.between u v uv).point t) = (Side.vertical false).point t) ∧
      (∀ t, F ((DirectedSide.between u w uw).point t) = Side.semicircle.point t) ∧
      (∀ t, F ((DirectedSide.between w v wv).point t) = (Side.vertical true).point t) := by
  have build {σ : Corner → Corner} {F : ℍ → ℍ} {injective : Function.Injective σ}
      (hF : Isometry F) (preserves : PreservesSideCoordinates σ F injective)
      (zero : σ u = .zero) (infinity : σ v = .infinity) (one : σ w = .one) :
      ∃ F : ℍ → ℍ, Isometry F ∧
        (∀ t, F ((DirectedSide.between u v uv).point t) = (Side.vertical false).point t) ∧
        (∀ t, F ((DirectedSide.between u w uw).point t) = Side.semicircle.point t) ∧
        (∀ t, F ((DirectedSide.between w v wv).point t) = (Side.vertical true).point t) := by
    refine ⟨F,hF,fun t => ?_,fun t => ?_,fun t => ?_⟩
    · exact (preserves uv t).trans (point_congr _ (by decide) zero infinity t)
    · exact (preserves uw t).trans (point_congr _ (by decide) zero one t)
    · exact (preserves wv t).trans (point_congr _ (by decide) one infinity t)
  have rot : PreservesSideCoordinates Corner.rotate rotate Corner.rotate_injective := by
    intro u v h t
    exact rotate_directed_point h t
  have ref : PreservesSideCoordinates Corner.reflect reflect Corner.reflect_injective := by
    intro u v h t
    exact reflect_directed_point h t
  have twice := rot.comp rot
  have identity : PreservesSideCoordinates id id Function.injective_id := by
    intro u v h t
    rfl
  cases u <;> cases v <;> cases w
  all_goals
    try (first | exact (uv rfl).elim | exact (uw rfl).elim | exact (wv rfl).elim)
  · exact build ((isometry_rotate.comp isometry_rotate).comp isometry_reflect) (twice.comp ref) rfl rfl rfl
  · exact build isometry_id identity rfl rfl rfl
  · exact build (isometry_rotate.comp isometry_rotate) twice rfl rfl rfl
  · exact build isometry_reflect ref rfl rfl rfl
  · exact build (isometry_rotate.comp isometry_reflect) (rot.comp ref) rfl rfl rfl
  · exact build isometry_rotate rot rfl rfl rfl

end
end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.exists_idealTriangle_normalization
