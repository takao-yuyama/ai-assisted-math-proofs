import WNNormalPatternIdealTriangle
import WNNormalPatternHyperbolicCorners

/-! Projective coordinates for the ideal triangle with corners zero, one
and infinity. Chords in the projective triangle are hyperbolic geodesic
segments. The coordinate on a directed side is strictly increasing in
the original edge parameter. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set
open scoped UpperHalfPlane ComplexConjugate

noncomputable section

abbrev Coordinates := ℝ × ℝ × ℝ

def total (p : Coordinates) : ℝ := p.1 + p.2.1 + p.2.2

def quadratic (p : Coordinates) : ℝ := p.1 * p.2.1 + (p.1 + p.2.1) * p.2.2

def raw (z : ℍ) : Coordinates := (1 - z.re,z.re,z.re ^ 2 + z.im ^ 2 - z.re)

def coordinates (z : ℍ) : Coordinates := (total (raw z))⁻¹ • raw z

theorem total_raw_pos (z : ℍ) : 0 < total (raw z) := by
  change 0 < 1 - z.re + z.re + (z.re ^ 2 + z.im ^ 2 - z.re)
  nlinarith [sq_nonneg (z.re - 1 / 2),sq_nonneg z.im]

private theorem total_smul (c : ℝ) (p : Coordinates) : total (c • p) = c * total p := by
  change c * p.1 + c * p.2.1 + c * p.2.2 = c * (p.1 + p.2.1 + p.2.2)
  ring

theorem total_coordinates (z : ℍ) : total (coordinates z) = 1 := by
  rw [coordinates,total_smul,inv_mul_cancel₀ (total_raw_pos z).ne']

/-- Recover a point from projective coordinates away from the ideal
vertices of the triangle. -/
def point (p : Coordinates) (finite : 0 < p.1 + p.2.1) (positive : 0 < quadratic p) : ℍ :=
  ⟨⟨p.2.1 / (p.1 + p.2.1),Real.sqrt (quadratic p) / (p.1 + p.2.1)⟩,
    div_pos (Real.sqrt_pos.2 positive) finite⟩

theorem raw_point (p : Coordinates) (finite : 0 < p.1 + p.2.1) (positive : 0 < quadratic p) :
    raw (point p finite positive) = (p.1 + p.2.1)⁻¹ • p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change 1 - p.2.1 / (p.1 + p.2.1) = (p.1 + p.2.1)⁻¹ * p.1
    field_simp [finite.ne']; ring
  · change p.2.1 / (p.1 + p.2.1) = (p.1 + p.2.1)⁻¹ * p.2.1
    ring
  · change (p.2.1 / (p.1 + p.2.1)) ^ 2 + (Real.sqrt (quadratic p) / (p.1 + p.2.1)) ^ 2 -
      p.2.1 / (p.1 + p.2.1) = (p.1 + p.2.1)⁻¹ * p.2.2
    rw [div_pow,div_pow,Real.sq_sqrt positive.le]
    unfold quadratic
    field_simp [finite.ne']; ring

private theorem coordinates_eq_of_raw {z : ℍ} {p : Coordinates} {k : ℝ} (ne : k ≠ 0)
    (unit : total p = 1) (scale : raw z = k • p) : coordinates z = p := by
  rw [coordinates,scale,total_smul,unit,mul_one,smul_smul,inv_mul_cancel₀ ne,one_smul]

theorem coordinates_point (p : Coordinates) (finite : 0 < p.1 + p.2.1) (positive : 0 < quadratic p)
    (unit : total p = 1) : coordinates (point p finite positive) = p :=
  coordinates_eq_of_raw (inv_ne_zero finite.ne') unit (raw_point p finite positive)

def corner : Corner → Coordinates
  | .zero => (1,0,0)
  | .one => (0,1,0)
  | .infinity => (0,0,1)

def blend (t : ℝ) (x y : Coordinates) : Coordinates := (1 - t) • x + t • y

theorem blend_reverse (t : ℝ) (x y : Coordinates) : blend (1 - t) y x = blend t x y := by
  unfold blend
  rw [show 1 - (1 - t) = t by ring,add_comm]

/-- Normalized projective coordinate on the oriented side. -/
def sideParameter (t : ℝ) : ℝ := t ^ 2 / (t ^ 2 + (1 - t) ^ 2)

private theorem parameter_den_pos (t : ℝ) : 0 < t ^ 2 + (1 - t) ^ 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem sideParameter_mem {t : ℝ} (inside : t ∈ Ioo (0 : ℝ) 1) :
    sideParameter t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨div_pos (sq_pos_of_pos inside.1) (parameter_den_pos t),?_⟩
  exact (div_lt_one (parameter_den_pos t)).mpr (lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr inside.2)))

theorem sideParameter_strictMonoOn : StrictMonoOn sideParameter (Ioo (0 : ℝ) 1) := by
  intro x hx y hy order
  rw [sideParameter,sideParameter,div_lt_div_iff₀ (parameter_den_pos x) (parameter_den_pos y)]
  have cross : (x * (1 - y)) ^ 2 < (y * (1 - x)) ^ 2 := by
    refine (sq_lt_sq₀ (mul_nonneg hx.1.le (sub_nonneg.mpr hy.2.le))
      (mul_nonneg hy.1.le (sub_nonneg.mpr hx.2.le))).mpr ?_
    nlinarith only [order]
  simp only [mul_pow] at cross
  nlinarith only [cross]

theorem sideParameter_mirror (t : ℝ) : sideParameter (1 - t) = 1 - sideParameter t := by
  unfold sideParameter
  rw [show 1 - (1 - t) = t by ring,add_comm ((1 - t) ^ 2) (t ^ 2)]
  field_simp [(parameter_den_pos t).ne']; ring

theorem side_coordinates (s : Side) (t : Ioo (0 : ℝ) 1) :
    coordinates (s.point t) = blend (sideParameter t.val) (corner s.first) (corner s.last) := by
  let x : ℝ := t.val
  let d := x ^ 2 + (1 - x) ^ 2
  have hd : 0 < d := parameter_den_pos x
  have hx : (1 - x) ≠ 0 := (sub_pos.mpr t.property.2).ne'
  cases s with
  | semicircle =>
    have p : raw (Side.semicircle.point t) = (1 - x ^ 2 / d,x ^ 2 / d,0) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (x ^ 2 / d) ^ 2 + (x * (1 - x) / d) ^ 2 - x ^ 2 / d = 0
      field_simp [hd.ne']
      dsimp [d]
      ring
    rw [coordinates,p]
    have unit : total (1 - x ^ 2 / d,x ^ 2 / d,0) = 1 := by
      change 1 - x ^ 2 / d + x ^ 2 / d + 0 = 1
      ring
    rw [unit,inv_one,one_smul]
    ext <;> simp [blend,corner,Side.first,Side.last,sideParameter,x,d]
  | vertical right =>
    let k : ℝ := d / (1 - x) ^ 2
    apply coordinates_eq_of_raw (k := k) (div_ne_zero hd.ne' (pow_ne_zero _ hx))
    · cases right <;> simp [Side.first,Side.last,blend,corner,total]
    · cases right
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change 1 - 0 = k * ((1 - x ^ 2 / d) * 1 + (x ^ 2 / d) * 0)
          dsimp [k]
          field_simp [hd.ne',hx]
          dsimp [d]
          ring
        · change 0 = k * ((1 - x ^ 2 / d) * 0 + (x ^ 2 / d) * 0)
          ring
        · change (0 : ℝ) ^ 2 + (x / (1 - x)) ^ 2 - 0 =
            k * ((1 - x ^ 2 / d) * 0 + (x ^ 2 / d) * 1)
          dsimp [k]
          field_simp [hd.ne',hx]; ring
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change 1 - 1 = k * ((1 - x ^ 2 / d) * 0 + (x ^ 2 / d) * 0)
          ring
        · change 1 = k * ((1 - x ^ 2 / d) * 1 + (x ^ 2 / d) * 0)
          dsimp [k]
          field_simp [hd.ne',hx]
          dsimp [d]
          ring
        · change (1 : ℝ) ^ 2 + (x / (1 - x)) ^ 2 - 1 =
            k * ((1 - x ^ 2 / d) * 0 + (x ^ 2 / d) * 1)
          dsimp [k]
          field_simp [hd.ne',hx]; ring

theorem directed_side_coordinates (s : DirectedSide) (t : Ioo (0 : ℝ) 1) :
    coordinates (s.point t) = blend (sideParameter t.val) (corner s.first) (corner s.last) := by
  rcases s with ⟨side,rev⟩
  cases rev
  · exact side_coordinates side t
  · let u : Ioo (0 : ℝ) 1 := ⟨1 - t.val,sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩
    change coordinates (side.point u) = blend (sideParameter t.val) (corner side.last) (corner side.first)
    rw [side_coordinates]
    change blend (sideParameter (1 - t.val)) (corner side.first) (corner side.last) = _
    rw [sideParameter_mirror,blend_reverse]

private def direction (b : ℍ) (p : Coordinates) : ℂ :=
  ⟨p.2.2 + p.2.1 + (b.re ^ 2 - b.im ^ 2) * (p.1 + p.2.1) - 2 * b.re * p.2.1,
    -2 * b.im * (p.2.1 - b.re * (p.1 + p.2.1))⟩

private theorem direction_raw (b z : ℍ) :
    direction b (raw z) = ((z : ℂ) - b) * conj ((z : ℂ) - conj (b : ℂ)) := by
  apply Complex.ext <;>
    simp only [direction,raw,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] <;> ring

private theorem direction_add (b : ℍ) (x y : Coordinates) :
    direction b (x + y) = direction b x + direction b y := by
  apply Complex.ext <;>
    simp [direction] <;> ring

private theorem direction_smul (b : ℍ) (r : ℝ) (p : Coordinates) :
    direction b (r • p) = r • direction b p := by
  apply Complex.ext <;>
    simp [direction,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

private theorem direction_self (b : ℍ) : direction b (raw b) = 0 := by
  rw [direction_raw,sub_self,zero_mul]

private theorem disk_product (a b c : ℍ) :
    ((a : ℂ) - b) * ((c : ℂ) - conj (b : ℂ)) *
      conj (((c : ℂ) - b) * ((a : ℂ) - conj (b : ℂ))) =
        direction b (raw a) * conj (direction b (raw c)) := by
  rw [direction_raw,direction_raw]
  simp only [map_mul,Complex.conj_conj]
  ring

private theorem opposite_directions_of_combination {x y : ℂ} {r s : ℝ}
    (r_nonneg : 0 ≤ r) (s_nonneg : 0 ≤ s) (nonzero : 0 < r + s)
    (eq : r • x + s • y = 0) :
    (x * conj y).im = 0 ∧ (x * conj y).re ≤ 0 := by
  have real : r * x.re + s * y.re = 0 := by
    simpa [Complex.real_smul,Complex.mul_re] using congrArg Complex.re eq
  have imag : r * x.im + s * y.im = 0 := by
    simpa [Complex.real_smul,Complex.mul_im] using congrArg Complex.im eq
  by_cases s_zero : s = 0
  · have r_pos : 0 < r := by linarith
    rw [s_zero,zero_smul,add_zero] at eq
    have x_zero : x = 0 := (smul_eq_zero.mp eq).resolve_left r_pos.ne'
    simp [x_zero]
  · have s_pos : 0 < s := lt_of_le_of_ne s_nonneg (Ne.symm s_zero)
    have y_real : y.re = -(r / s) * x.re := by
      field_simp [s_zero]
      nlinarith only [real]
    have y_imag : y.im = -(r / s) * x.im := by
      field_simp [s_zero]
      nlinarith only [imag]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,y_real,y_imag]
    refine ⟨by ring,?_⟩
    have nonneg : 0 ≤ (r / s) * (x.re ^ 2 + x.im ^ 2) :=
      mul_nonneg (div_nonneg r_nonneg s_pos.le) (by positivity)
    nlinarith only [nonneg]

/-- If the projective coordinate of the middle point is a convex
combination of the endpoint coordinates, distances add at that point. -/
theorem dist_eq_add_dist_of_blend (a b c : ℍ) {t : ℝ} (inside : t ∈ Icc 0 1)
    (between : coordinates b = blend t (coordinates a) (coordinates c)) :
    dist a c = dist a b + dist b c := by
  let r := (1 - t) * (total (raw a))⁻¹
  let s := t * (total (raw c))⁻¹
  have combo := congrArg (direction b) between
  simp only [blend,direction_add,coordinates,direction_smul,smul_smul,direction_self,smul_zero] at combo
  have a_pos := inv_pos.mpr (total_raw_pos a)
  have c_pos := inv_pos.mpr (total_raw_pos c)
  have r_nonneg : 0 ≤ r := mul_nonneg (sub_nonneg.mpr inside.2) a_pos.le
  have s_nonneg : 0 ≤ s := mul_nonneg inside.1 c_pos.le
  have nonzero : 0 < r + s := by
    obtain zero | pos := eq_or_lt_of_le inside.1
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) a_pos) s_nonneg
    · exact add_pos_of_nonneg_of_pos r_nonneg (mul_pos pos c_pos)
  have opp := opposite_directions_of_combination r_nonneg s_nonneg nonzero combo.symm
  apply dist_eq_dist_add_of_opposite_directions a b c <;> rw [disk_product]
  · exact opp.1
  · exact opp.2

def determinant (x y z : Coordinates) : ℝ :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) -
    x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1) +
      x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)

private theorem disk_product_im (a b c : ℍ) :
    (direction b (raw a) * conj (direction b (raw c))).im =
      2 * b.im * determinant (raw a) (raw b) (raw c) := by
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,direction,raw,determinant]
  ring

private theorem determinant_coordinates (a b c : ℍ) :
    determinant (coordinates a) (coordinates b) (coordinates c) =
      ((total (raw a))⁻¹ * (total (raw b))⁻¹ * (total (raw c))⁻¹) *
        determinant (raw a) (raw b) (raw c) := by
  simp [determinant,coordinates]
  ring

/-- The noncollinearity criterion for an angle is exactly nonvanishing
of the determinant of its three projective coordinate vectors. -/
theorem noncollinearAt_iff (a b c : ℍ) :
    NoncollinearAt a b c ↔ determinant (coordinates a) (coordinates b) (coordinates c) ≠ 0 := by
  rw [NoncollinearAt,disk_product,disk_product_im,determinant_coordinates]
  have left : 2 * b.im ≠ 0 := by positivity
  have right : (total (raw a))⁻¹ * (total (raw b))⁻¹ * (total (raw c))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (total_raw_pos a).ne') (inv_ne_zero (total_raw_pos b).ne'))
      (inv_ne_zero (total_raw_pos c).ne')
  simp [left,right]

/-- Normalized coordinates in the closed ideal triangle with its ideal
vertices removed. -/
structure InTriangle (p : Coordinates) : Prop where
  zero_nonneg : 0 ≤ p.1
  one_nonneg : 0 ≤ p.2.1
  infinity_nonneg : 0 ≤ p.2.2
  unit : total p = 1
  quadratic_pos : 0 < quadratic p

theorem InTriangle.finite {p : Coordinates} (h : InTriangle p) : 0 < p.1 + p.2.1 := by
  by_contra! outside
  have a : p.1 = 0 := by linarith [h.zero_nonneg,h.one_nonneg]
  have b : p.2.1 = 0 := by linarith [h.zero_nonneg,h.one_nonneg]
  have positive := h.quadratic_pos
  simp [quadratic,a,b] at positive

theorem corner_blend_mem {c d : Corner} (ne : c ≠ d) {t : ℝ} (inside : t ∈ Ioo 0 1) :
    InTriangle (blend t (corner c) (corner d)) := by
  have t_pos : 0 < t := inside.1
  have rest_pos := sub_pos.mpr inside.2
  cases c <;> cases d <;> try exact (ne rfl).elim
  all_goals
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [blend,corner,total,quadratic,t_pos.le,rest_pos.le,
        mul_pos t_pos rest_pos,mul_pos rest_pos t_pos]

theorem directed_side_mem (s : DirectedSide) (t : Ioo (0 : ℝ) 1) (different : s.first ≠ s.last) :
    InTriangle (coordinates (s.point t)) := by
  rw [directed_side_coordinates]
  exact corner_blend_mem different (sideParameter_mem t.property)

theorem blend_mem {p q : Coordinates} (hp : InTriangle p) (hq : InTriangle q) {t : ℝ}
    (inside : t ∈ Icc 0 1) : InTriangle (blend t p q) := by
  have left := sub_nonneg.mpr inside.2
  have right := inside.1
  have a := hp.zero_nonneg
  have b := hp.one_nonneg
  have c := hp.infinity_nonneg
  have d := hq.zero_nonneg
  have e := hq.one_nonneg
  have f := hq.infinity_nonneg
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg left a) (mul_nonneg right d)
  · exact add_nonneg (mul_nonneg left b) (mul_nonneg right e)
  · exact add_nonneg (mul_nonneg left c) (mul_nonneg right f)
  · calc
      _ = (1 - t) * total p + t * total q := by simp [total,blend]; ring
      _ = 1 := by rw [hp.unit,hq.unit]; ring
  · rcases eq_or_lt_of_le right with zero | pos
    · rw [← zero]
      simpa [blend] using hp.quadratic_pos
    · have cross : 0 ≤ p.1 * (q.2.1 + q.2.2) + p.2.1 * (q.1 + q.2.2) + p.2.2 * (q.1 + q.2.1) := by
        positivity
      have term₁ : 0 ≤ (1 - t) ^ 2 * quadratic p := mul_nonneg (sq_nonneg _) hp.quadratic_pos.le
      have term₂ : 0 < t ^ 2 * quadratic q := mul_pos (sq_pos_of_pos pos) hq.quadratic_pos
      have term₃ := mul_nonneg (mul_nonneg left right) cross
      calc
        _ = (1 - t) ^ 2 * quadratic p + t ^ 2 * quadratic q +
              (1 - t) * t * (p.1 * (q.2.1 + q.2.2) + p.2.1 * (q.1 + q.2.2) +
                p.2.2 * (q.1 + q.2.1)) := by simp [quadratic,blend]; ring
        _ > 0 := by linarith only [term₁,term₂,term₃]

theorem determinant_blend_middle (t : ℝ) (x y z : Coordinates) :
    determinant x (blend t x y) z = t * determinant x y z := by
  simp [determinant,blend]
  ring

private theorem cramer_identity (x x' y y' : Coordinates) :
    determinant x x' y' • y =
      determinant y x' y' • x + determinant x y y' • x' + determinant x x' y • y' := by
  apply Prod.ext
  · simp [determinant]; ring
  · apply Prod.ext
    · simp [determinant]; ring
    · simp [determinant]; ring

private theorem div_add_mem_open {r s : ℝ} (positive : 0 < r * s) :
    r / (r + s) ∈ Ioo 0 1 := by
  rcases mul_pos_iff.mp positive with ⟨r_pos,s_pos⟩ | ⟨r_neg,s_neg⟩
  · have sum : 0 < r + s := add_pos r_pos s_pos
    exact ⟨div_pos r_pos sum,(div_lt_one sum).mpr (by linarith)⟩
  · have sum : r + s < 0 := add_neg r_neg s_neg
    exact ⟨div_pos_of_neg_of_neg r_neg sum,(div_lt_iff_of_neg sum).mpr (by linarith)⟩

private theorem blend_component_eq (x x' y y' d r s b : ℝ) (sum : r + s = d - b)
    (nonzero : d - b ≠ 0) (cramer : d * y = r * x + s * x' + b * y') :
    (1 - s / (d - b)) * x + (s / (d - b)) * x' =
      (1 - (-b) / (d - b)) * y + ((-b) / (d - b)) * y' := by
  apply (mul_right_cancel₀ (b := d - b) nonzero)
  have frac₁ : s / (d - b) * (d - b) = s := div_mul_cancel₀ _ nonzero
  have frac₂ : (-b) / (d - b) * (d - b) = -b := div_mul_cancel₀ _ nonzero
  calc
    _ = (d - b - s) * x + s * x' := by
      linear_combination x' * frac₁ - x * frac₁
    _ = d * y - b * y' := by
      linear_combination - cramer - x * sum
    _ = _ := by
      linear_combination y * frac₂ - y' * frac₂

/-- Two chords in the normalized projective plane meet in their
interiors if each has its endpoints on opposite sides of the other's line. -/
theorem exists_blend_eq_of_opposite_sides (x x' y y' : Coordinates)
    (unit_x : total x = 1) (unit_x' : total x' = 1) (unit_y : total y = 1) (unit_y' : total y' = 1)
    (across_x : determinant x x' y * determinant x x' y' < 0)
    (across_y : determinant y y' x * determinant y y' x' < 0) :
    ∃ t u : ℝ, t ∈ Ioo 0 1 ∧ u ∈ Ioo 0 1 ∧ blend t x x' = blend u y y' := by
  let d := determinant x x' y'
  let r := determinant y x' y'
  let s := determinant x y y'
  let b := determinant x x' y
  have crossed : 0 < (-b) * d := by rw [neg_mul]; exact neg_pos.mpr across_x
  have product : 0 < s * r := by
    have rot : s = determinant y y' x := by unfold s determinant; ring
    have neg : r = -determinant y y' x' := by unfold r determinant; ring
    rw [rot,neg,mul_neg]
    exact neg_pos.mpr across_y
  have cramer : d • y = r • x + s • x' + b • y' := cramer_identity x x' y y'
  have sum : r + s = d - b := by
    have eq := congrArg total cramer
    have added (p q : Coordinates) : total (p + q) = total p + total q := by simp [total]; ring
    simp only [added,total_smul,unit_x,unit_x',unit_y,unit_y',mul_one] at eq
    linarith only [eq]
  have nonzero : d - b ≠ 0 := by
    rw [← sum]
    rcases mul_pos_iff.mp product with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> linarith
  have t_inside : s / (d - b) ∈ Ioo 0 1 := by
    rw [← sum,add_comm r s]
    exact div_add_mem_open product
  have u_inside : -b / (d - b) ∈ Ioo 0 1 := by
    rw [show d - b = -b + d by ring]
    exact div_add_mem_open crossed
  refine ⟨s / (d - b),-b / (d - b),t_inside,u_inside,?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact blend_component_eq _ _ _ _ d r s b sum nonzero (congrArg Prod.fst cramer)
  · exact blend_component_eq _ _ _ _ d r s b sum nonzero (congrArg (fun z => z.2.1) cramer)
  · exact blend_component_eq _ _ _ _ d r s b sum nonzero (congrArg (fun z => z.2.2) cramer)

/-- A transverse meeting of two projective chords supplies an actual
hyperbolic point between both pairs of endpoints, with a turn when the
first endpoint is joined to the other chord's last endpoint. -/
theorem exists_crossing_of_blend (a a' b b' : ℍ)
    (ha : InTriangle (coordinates a)) (ha' : InTriangle (coordinates a'))
    {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Icc 0 1)
    (meet : blend u (coordinates a) (coordinates a') = blend v (coordinates b) (coordinates b'))
    (transverse : determinant (coordinates a) (coordinates a') (coordinates b') ≠ 0) :
    ∃ z : ℍ, dist a a' = dist a z + dist z a' ∧
      dist b b' = dist b z + dist z b' ∧ NoncollinearAt a z b' := by
  let p := blend u (coordinates a) (coordinates a')
  have interior : InTriangle p := blend_mem ha ha' ⟨hu.1.le,hu.2.le⟩
  let z := point p interior.finite interior.quadratic_pos
  have coord : coordinates z = p := coordinates_point p interior.finite interior.quadratic_pos interior.unit
  refine ⟨z,dist_eq_add_dist_of_blend a z a' ⟨hu.1.le,hu.2.le⟩ coord,
    dist_eq_add_dist_of_blend b z b' hv (coord.trans meet),?_⟩
  rw [noncollinearAt_iff,coord,show p = blend u (coordinates a) (coordinates a') from rfl,
    determinant_blend_middle]
  exact mul_ne_zero hu.1.ne' transverse

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
