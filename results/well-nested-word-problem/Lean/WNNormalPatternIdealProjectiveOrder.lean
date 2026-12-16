import WNNormalPatternIdealProjective

/-! Moving the three open-edge points strictly monotonically along their
sides preserves their orientation. In particular the side-of-line tests
for affine normal arcs agree with those for the ideal geodesic chords. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set

noncomputable section

private def sideAffine (s : Side) (t : ℝ) : Coordinates :=
  blend t (corner s.first) (corner s.last)

def directedAffine (s : DirectedSide) (t : ℝ) : Coordinates :=
  blend t (corner s.first) (corner s.last)

theorem determinant_cycle (x y z : Coordinates) :
    determinant x y z = determinant y z x := by unfold determinant; ring

theorem determinant_swap_last (x y z : Coordinates) :
    determinant x y z = -determinant x z y := by unfold determinant; ring

private theorem det_same_side (s : Side) (x y : ℝ) (z : Coordinates) :
    determinant (sideAffine s x) (sideAffine s y) z =
      (y - x) * determinant (corner s.first) (corner s.last) z := by
  simp [determinant,sideAffine,blend]
  ring

private theorem coefficient_signs (s d : Side) {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (0 < determinant (corner s.first) (corner s.last) (sideAffine d u) ↔
      0 < determinant (corner s.first) (corner s.last) (sideAffine d v)) ∧
    (determinant (corner s.first) (corner s.last) (sideAffine d u) < 0 ↔
      determinant (corner s.first) (corner s.last) (sideAffine d v) < 0) := by
  have u_pos := hu.1
  have v_pos := hv.1
  have u_lt := hu.2
  have v_lt := hv.2
  have u_rest := sub_pos.mpr hu.2
  have v_rest := sub_pos.mpr hv.2
  rcases s with _ | (_ | _) <;> rcases d with _ | (_ | _)
  all_goals
    simp [determinant,sideAffine,blend,corner,Side.first,Side.last,
      u_pos,v_pos,u_rest,v_rest,not_lt_of_ge u_pos.le,not_lt_of_ge v_pos.le,
      not_lt_of_ge u_rest.le,not_lt_of_ge v_rest.le,u_lt,v_lt,u_lt.not_gt,v_lt.not_gt]

private theorem order_iff {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    sideParameter x < sideParameter y ↔ x < y := by
  refine ⟨fun less => lt_of_not_ge fun ge => ?_,sideParameter_strictMonoOn hx hy⟩
  rcases eq_or_lt_of_le ge with equal | gt
  · exact (ne_of_gt less) (congrArg sideParameter equal)
  · exact (sideParameter_strictMonoOn hy hx gt).not_gt less

theorem sideParameter_lt_sideParameter_iff {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    sideParameter x < sideParameter y ↔ x < y := order_iff hx hy

private theorem det_same_side_pos (s d : Side) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    0 < determinant (sideAffine s x) (sideAffine s y) (sideAffine d z) ↔
      0 < determinant (sideAffine s (sideParameter x)) (sideAffine s (sideParameter y))
        (sideAffine d (sideParameter z)) := by
  obtain ⟨positive,negative⟩ := coefficient_signs s d hz (sideParameter_mem hz)
  simp only [det_same_side,mul_pos_iff,sub_pos,sub_neg,order_iff hx hy,order_iff hy hx,
    positive,negative]

private theorem standard_det_neg {x y z : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hz : z ∈ Ioo 0 1) :
    determinant (sideAffine .semicircle x) (sideAffine (.vertical false) y) (sideAffine (.vertical true) z) < 0 := by
  have eval : determinant (sideAffine .semicircle x) (sideAffine (.vertical false) y)
      (sideAffine (.vertical true) z) = -((1 - x) * y * (1 - z) + x * (1 - y) * z) := by
    simp [determinant,sideAffine,blend,corner,Side.first,Side.last]
    ring
  rw [eval]
  exact neg_neg_of_pos (add_pos (mul_pos (mul_pos (sub_pos.mpr hx.2) hy.1) (sub_pos.mpr hz.2))
    (mul_pos (mul_pos hx.1 (sub_pos.mpr hy.2)) hz.1))

private theorem cycle_neg {x y z : Coordinates} (h : determinant x y z < 0) :
    determinant y z x < 0 := (determinant_cycle x y z) ▸ h

private theorem cycle_pos {x y z : Coordinates} (h : 0 < determinant x y z) :
    0 < determinant y z x := (determinant_cycle x y z) ▸ h

private theorem swap_pos {x y z : Coordinates} (h : determinant x y z < 0) :
    0 < determinant x z y := by
  rw [determinant_swap_last x z y]
  exact neg_pos.mpr h

set_option maxHeartbeats 1500000 in
private theorem distinct_sides_pos (s d e : Side)
    (hsd : s ≠ d) (hde : d ≠ e) (hes : e ≠ s) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    {p q r : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) :
    0 < determinant (sideAffine s x) (sideAffine d y) (sideAffine e z) ↔
      0 < determinant (sideAffine s p) (sideAffine d q) (sideAffine e r) := by
  rcases s with _ | (_ | _) <;> rcases d with _ | (_ | _) <;> rcases e with _ | (_ | _)
  all_goals try first | exact (hsd rfl).elim | exact (hde rfl).elim | exact (hes rfl).elim
  all_goals
    first
    | exact iff_of_false (standard_det_neg hx hy hz).not_gt (standard_det_neg hp hq hr).not_gt
    | exact iff_of_false (cycle_neg (standard_det_neg hz hx hy)).not_gt
        (cycle_neg (standard_det_neg hr hp hq)).not_gt
    | exact iff_of_false (cycle_neg (cycle_neg (standard_det_neg hy hz hx))).not_gt
        (cycle_neg (cycle_neg (standard_det_neg hq hr hp))).not_gt
    | exact iff_of_true (swap_pos (standard_det_neg hx hz hy)) (swap_pos (standard_det_neg hp hr hq))
    | exact iff_of_true (cycle_pos (swap_pos (standard_det_neg hz hy hx)))
        (cycle_pos (swap_pos (standard_det_neg hr hq hp)))
    | exact iff_of_true (cycle_pos (cycle_pos (swap_pos (standard_det_neg hy hx hz))))
        (cycle_pos (cycle_pos (swap_pos (standard_det_neg hq hp hr))))

private theorem side_det_pos (s d e : Side) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    0 < determinant (sideAffine s x) (sideAffine d y) (sideAffine e z) ↔
      0 < determinant (sideAffine s (sideParameter x)) (sideAffine d (sideParameter y))
        (sideAffine e (sideParameter z)) := by
  classical
  by_cases hsd : s = d
  · subst d
    exact det_same_side_pos s e hx hy hz
  by_cases hde : d = e
  · subst e
    rw [determinant_cycle (sideAffine s x),determinant_cycle (sideAffine s (sideParameter x))]
    exact det_same_side_pos d s hy hz hx
  by_cases hes : e = s
  · subst e
    rw [← determinant_cycle (sideAffine s z),← determinant_cycle (sideAffine s (sideParameter z))]
    exact det_same_side_pos s d hz hx hy
  exact distinct_sides_pos s d e hsd hde hes hx hy hz
    (sideParameter_mem hx) (sideParameter_mem hy) (sideParameter_mem hz)

private def directedParameter (s : DirectedSide) (t : ℝ) := if s.reversed then 1 - t else t

private theorem directedAffine_eq (s : DirectedSide) (t : ℝ) :
    directedAffine s t = sideAffine s.side (directedParameter s t) := by
  rcases s with ⟨side,flip⟩
  cases flip
  · rfl
  · exact (blend_reverse t (corner side.last) (corner side.first)).symm

private theorem directedParameter_mem (s : DirectedSide) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    directedParameter s t ∈ Ioo 0 1 := by
  unfold directedParameter
  split_ifs
  · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  · exact ht

private theorem directedParameter_comp (s : DirectedSide) (t : ℝ) :
    directedParameter s (sideParameter t) = sideParameter (directedParameter s t) := by
  unfold directedParameter
  split_ifs
  · exact (sideParameter_mirror t).symm
  · rfl

/-- Strict signs of determinants of three open-edge points are
unchanged by moving them to the projective edge coordinates. -/
theorem directed_det_pos_iff (s d e : DirectedSide) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    0 < determinant (directedAffine s x) (directedAffine d y) (directedAffine e z) ↔
      0 < determinant (directedAffine s (sideParameter x)) (directedAffine d (sideParameter y))
        (directedAffine e (sideParameter z)) := by
  simp only [directedAffine_eq,directedParameter_comp]
  exact side_det_pos s.side d.side e.side
    (directedParameter_mem s hx) (directedParameter_mem d hy) (directedParameter_mem e hz)

theorem directed_det_neg_iff (s d e : DirectedSide) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    determinant (directedAffine s x) (directedAffine d y) (directedAffine e z) < 0 ↔
      determinant (directedAffine s (sideParameter x)) (directedAffine d (sideParameter y))
        (directedAffine e (sideParameter z)) < 0 := by
  rw [determinant_swap_last (directedAffine s x),
    determinant_swap_last (directedAffine s (sideParameter x)),neg_lt_zero,neg_lt_zero]
  exact directed_det_pos_iff s e d hx hz hy


private theorem sideCorners_det_ne {s d : Side} (different : s ≠ d) {t : ℝ}
    (inside : t ∈ Ioo 0 1) :
    determinant (corner s.first) (corner s.last) (sideAffine d t) ≠ 0 := by
  have positive := inside.1.ne'
  have rest := (sub_pos.mpr inside.2).ne'
  have less : t - 1 ≠ 0 := (sub_neg.mpr inside.2).ne
  rcases s with _ | (_ | _) <;> rcases d with _ | (_ | _)
  all_goals first | exact (different rfl).elim |
    simp [determinant, sideAffine, blend, corner, Side.first, Side.last, positive, rest, less]

private theorem sideAffine_det_ne_of_distinct_sides {s d e : Side}
    (hsd : s ≠ d) (hse : s ≠ e) (hde : d ≠ e) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    determinant (sideAffine s x) (sideAffine d y) (sideAffine e z) ≠ 0 := by
  rcases s with _ | (_ | _) <;> rcases d with _ | (_ | _) <;> rcases e with _ | (_ | _)
  all_goals try first | exact (hsd rfl).elim | exact (hse rfl).elim | exact (hde rfl).elim
  all_goals
    first
    | exact (standard_det_neg hx hy hz).ne
    | exact (cycle_neg (standard_det_neg hz hx hy)).ne
    | exact (cycle_neg (cycle_neg (standard_det_neg hy hz hx))).ne
    | exact (swap_pos (standard_det_neg hx hz hy)).ne'
    | exact (cycle_pos (swap_pos (standard_det_neg hz hy hx))).ne'
    | exact (cycle_pos (cycle_pos (swap_pos (standard_det_neg hy hx hz)))).ne'

/-- Two different far marks on the other sides cannot lie on the
same line through an open mark of the near side. -/
theorem directedAffine_det_ne_of_other_endpoints {s d e : DirectedSide}
    (hsd : s.side ≠ d.side) (hse : s.side ≠ e.side) {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    (far : directedAffine d y ≠ directedAffine e z) :
    determinant (directedAffine s x) (directedAffine d y) (directedAffine e z) ≠ 0 := by
  simp only [directedAffine_eq] at far ⊢
  by_cases same : d.side = e.side
  · rw [← same] at far ⊢
    have different : directedParameter e z - directedParameter d y ≠ 0 := by
      intro equal
      exact far (congrArg (sideAffine d.side) (sub_eq_zero.mp equal).symm)
    rw [determinant_cycle, det_same_side]
    exact mul_ne_zero different (sideCorners_det_ne hsd.symm (directedParameter_mem s hx))
  · exact sideAffine_det_ne_of_distinct_sides hsd hse same
      (directedParameter_mem s hx) (directedParameter_mem d hy) (directedParameter_mem e hz)

/-- A nonzero motion along the near side and a chord to a different
side are transverse in normalized projective coordinates. -/
theorem directedAffine_sideVelocity_det_ne {s d : DirectedSide} (separate : s.side ≠ d.side)
    (x : ℝ) {y k : ℝ} (hy : y ∈ Ioo 0 1) (moves : k ≠ 0) :
    determinant (directedAffine s x) (directedAffine d y)
      (k • (corner s.last - corner s.first)) ≠ 0 := by
  have factor :
      determinant (directedAffine s x) (directedAffine d y)
        (k • (corner s.last - corner s.first)) =
      -k * determinant (corner s.first) (corner s.last) (directedAffine d y) := by
    simp [determinant, directedAffine, blend]
    ring
  rw [factor, directedAffine_eq d]
  apply mul_ne_zero (neg_ne_zero.mpr moves)
  have other := sideCorners_det_ne separate (directedParameter_mem d hy)
  rcases s with ⟨side, flip⟩
  cases flip
  · exact other
  · change determinant (corner side.last) (corner side.first)
      (sideAffine d.side (directedParameter d y)) ≠ 0
    rw [determinant_cycle, determinant_swap_last]
    exact neg_ne_zero.mpr other

private theorem det_blend_first (t : ℝ) (x x' y z : Coordinates) :
    determinant (blend t x x') y z =
      (1 - t) * determinant x y z + t * determinant x' y z := by
  simp [determinant,blend]
  ring

private theorem det_blend_last (t : ℝ) (x y z z' : Coordinates) :
    determinant x y (blend t z z') =
      (1 - t) * determinant x y z + t * determinant x y z' := by
  simp [determinant,blend]
  ring

private theorem det_first_last_eq (x y : Coordinates) : determinant x y x = 0 := by unfold determinant; ring

private theorem det_last_eq (x y : Coordinates) : determinant x y y = 0 := by unfold determinant; ring

private theorem det_first_eq (x y : Coordinates) : determinant x x y = 0 := by unfold determinant; ring

private theorem mul_neg_of_blend_eq_zero {t x y : ℝ} (ht : t ∈ Ioo 0 1) (hne : y ≠ 0)
    (h : (1 - t) * x + t * y = 0) : x * y < 0 := by
  have rest := sub_pos.mpr ht.2
  have eq : x = -(t / (1 - t)) * y := by
    field_simp [rest.ne']
    nlinarith only [h]
  rw [eq,show -(t / (1 - t)) * y * y = -(t / (1 - t)) * y ^ 2 by ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos ht.1 rest)) (sq_pos_of_ne_zero hne)

/-- Meeting at interior points of both chords, with the last endpoint
off the first line, implies the two strict opposite-side tests. -/
theorem opposite_sides_of_blend_eq (x x' y y' : Coordinates)
    {t u : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (hit : blend t x x' = blend u y y') (hne : determinant x x' y' ≠ 0) :
    determinant x x' y * determinant x x' y' < 0 ∧
      determinant y y' x * determinant y y' x' < 0 := by
  have left := congrArg (determinant x x') hit.symm
  simp only [det_blend_last,det_first_last_eq,det_last_eq,mul_zero,add_zero] at left
  have right := congrArg (determinant y y') hit
  simp only [det_blend_last,det_first_last_eq,det_last_eq,mul_zero,add_zero] at right
  have other : determinant y y' x' ≠ 0 := by
    intro h
    have cross := congrArg (fun p => determinant p x' y') hit
    simp only [det_blend_first,det_first_eq,det_first_last_eq,mul_zero,add_zero] at cross
    rw [determinant_swap_last y x' y',h,neg_zero,mul_zero] at cross
    exact mul_ne_zero (sub_pos.mpr ht.2).ne' hne cross
  exact ⟨mul_neg_of_blend_eq_zero hu hne left,mul_neg_of_blend_eq_zero ht other right⟩

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
