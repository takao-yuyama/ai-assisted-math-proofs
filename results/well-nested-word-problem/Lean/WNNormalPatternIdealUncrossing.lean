import WNNormalPatternIdealProjectiveOrder

/-! Comparing the lengths of the two pairings of endpoints on an ideal
triangle. The projective coordinate preserves order on every side. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set
open scoped UpperHalfPlane

noncomputable section

private def cornerFrame (u v w : Corner) (p : Coordinates) : Coordinates :=
  p.1 • corner u + p.2.1 • corner v + p.2.2 • corner w

private theorem determinant_cornerFrame (u v w : Corner) (x y z : Coordinates) :
    determinant (cornerFrame u v w x) (cornerFrame u v w y) (cornerFrame u v w z) =
      determinant (corner u) (corner v) (corner w) * determinant x y z := by
  simp [cornerFrame, determinant]
  ring

private theorem cornerVolume_ne_zero {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    determinant (corner u) (corner v) (corner w) ≠ 0 := by
  cases u <;> cases v <;> cases w <;> simp_all [determinant,corner]

private theorem first_side {u v : Corner} (uv : u ≠ v) (w : Corner)
    (t : Ioo (0 : ℝ) 1) :
    coordinates ((DirectedSide.between u v uv).point t) =
      cornerFrame u v w (1 - sideParameter t.val,sideParameter t.val,0) := by
  rw [directed_side_coordinates]
  simp [cornerFrame,blend]

private theorem second_side {u w : Corner} (uw : u ≠ w) (v : Corner)
    (t : Ioo (0 : ℝ) 1) :
    coordinates ((DirectedSide.between u w uw).point t) =
      cornerFrame u v w (1 - sideParameter t.val,0,sideParameter t.val) := by
  rw [directed_side_coordinates]
  simp [cornerFrame,blend]

private theorem third_side {v w : Corner} (vw : v ≠ w) (u : Corner)
    (t : Ioo (0 : ℝ) 1) :
    coordinates ((DirectedSide.between v w vw).point t) =
      cornerFrame u v w (0,1 - sideParameter t.val,sideParameter t.val) := by
  rw [directed_side_coordinates]
  simp [cornerFrame,blend]

private theorem between_mem {u v : Corner} (uv : u ≠ v) (t : Ioo (0 : ℝ) 1) :
    InTriangle (coordinates ((DirectedSide.between u v uv).point t)) :=
  directed_side_mem _ _ (by simpa using uv)

/-- The product of the signed determinants for the two endpoints of
the second chord, measured against the first chord's line. -/
def chordSideProduct (a a' b b' : ℍ) : ℝ :=
  determinant (coordinates a) (coordinates a') (coordinates b) *
    determinant (coordinates a) (coordinates a') (coordinates b')

/-- Each open chord separates the endpoints of the other. This is
equivalent to a transverse meeting in the interior of both chords. -/
def ChordsCross (a a' b b' : ℍ) : Prop :=
  chordSideProduct a a' b b' < 0 ∧ chordSideProduct b b' a a' < 0


private theorem chordsCross_of_corner_coordinates {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {a a' b b' : ℍ} {x x' y y' : Coordinates}
    (xa : coordinates a = cornerFrame u v w x) (xa' : coordinates a' = cornerFrame u v w x')
    (yb : coordinates b = cornerFrame u v w y) (yb' : coordinates b' = cornerFrame u v w y')
    (oppositeX : determinant x x' y * determinant x x' y' < 0)
    (oppositeY : determinant y y' x * determinant y y' x' < 0) :
    ChordsCross a a' b b' := by
  let volume := determinant (corner u) (corner v) (corner w)
  have transported {r s : ℝ} (h : r * s < 0) : (volume * r) * (volume * s) < 0 := by
    rw [show volume * r * (volume * s) = volume ^ 2 * (r * s) by ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (cornerVolume_ne_zero uv uw vw)) h
  have crossX : determinant (coordinates a) (coordinates a') (coordinates b) *
      determinant (coordinates a) (coordinates a') (coordinates b') < 0 := by
    rw [xa,xa',yb,yb',determinant_cornerFrame,determinant_cornerFrame]
    exact transported oppositeX
  have crossY : determinant (coordinates b) (coordinates b') (coordinates a) *
      determinant (coordinates b) (coordinates b') (coordinates a') < 0 := by
    rw [xa,xa',yb,yb',determinant_cornerFrame,determinant_cornerFrame]
    exact transported oppositeY
  exact ⟨crossX, crossY⟩

/-- Exchanging the two far endpoints of transverse chords strictly
decreases their combined length. -/
theorem ChordsCross.dist_sum_lt_exchange {a a' b b' : ℍ} (cross : ChordsCross a a' b b')
    (ha : InTriangle (coordinates a)) (ha' : InTriangle (coordinates a')) :
    dist a b' + dist b a' < dist a a' + dist b b' := by
  obtain ⟨t,s,ht,hs,meet⟩ := exists_blend_eq_of_opposite_sides _ _ _ _
    (total_coordinates a) (total_coordinates a') (total_coordinates b) (total_coordinates b')
    cross.1 cross.2
  have nonzero : determinant (coordinates a) (coordinates a') (coordinates b') ≠ 0 := by
    intro zero
    have signed := cross.1
    unfold chordSideProduct at signed
    rw [zero,mul_zero] at signed
    exact (lt_irrefl 0) signed
  obtain ⟨p,first,second,turn⟩ := exists_crossing_of_blend a a' b b' ha ha'
    ht ⟨hs.1.le,hs.2.le⟩ meet nonzero
  exact dist_sum_lt_of_repairing a a' b b' p first second turn

/-- Reversed orders on sides with a common initial corner give transverse chords. -/
theorem chordsCross_of_opposite_orders_from_corner {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Ioo (0 : ℝ) 1}
    (hx : x.val < x'.val) (hy : y'.val < y.val) :
    let S := DirectedSide.between u v uv
    let T := DirectedSide.between u w uw
    ChordsCross (S.point x) (T.point y) (S.point x') (T.point y') := by
  dsimp only
  let p := sideParameter x.val
  let p' := sideParameter x'.val
  let q := sideParameter y.val
  let q' := sideParameter y'.val
  have pp' : p < p' := sideParameter_strictMonoOn x.property x'.property hx
  have qq' : q' < q := sideParameter_strictMonoOn y'.property y.property hy
  have hp := (sideParameter_mem x.property).1
  have hp' := (sideParameter_mem x'.property).1
  have hq := (sideParameter_mem y.property).1
  have hq' := (sideParameter_mem y'.property).1
  let a : Coordinates := (1-p,p,0)
  let a' : Coordinates := (1-q,0,q)
  let b : Coordinates := (1-p',p',0)
  let b' : Coordinates := (1-q',0,q')
  have da : determinant a a' b = (p-p')*q := by simp [determinant,a,a',b]; ring
  have da' : determinant a a' b' = p*(q-q') := by simp [determinant,a,a',b']; ring
  have db : determinant b b' a = (p'-p)*q' := by simp [determinant,b,b',a]; ring
  have db' : determinant b b' a' = p'*(q'-q) := by simp [determinant,b,b',a']; ring
  exact chordsCross_of_corner_coordinates uv uw vw
    (first_side uv w x) (second_side uw v y) (first_side uv w x') (second_side uw v y')
    (by rw [da,da']; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr pp') hq)
          (mul_pos hp (sub_pos.mpr qq')))
    (by rw [db,db']; exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr pp') hq')
          (mul_neg_of_pos_of_neg hp' (sub_neg.mpr qq')))

/-- Two sides directed from a common corner. Reversed orders on the
two sides give crossing chords, and pairing the near endpoints
together strictly reduces the sum of lengths. -/
theorem dist_sum_lt_of_opposite_orders_from_corner {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Ioo (0 : ℝ) 1}
    (hx : x.val < x'.val) (hy : y'.val < y.val) :
    let S := DirectedSide.between u v uv
    let T := DirectedSide.between u w uw
    dist (S.point x) (T.point y') + dist (S.point x') (T.point y) <
      dist (S.point x) (T.point y) + dist (S.point x') (T.point y') :=
  (chordsCross_of_opposite_orders_from_corner uv uw vw hx hy).dist_sum_lt_exchange
    (between_mem uv x) (between_mem uw y)

/-- The reversed order on a common side forces a transverse meeting. -/
theorem chordsCross_of_reversed_order_on_common_side {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' : Ioo (0 : ℝ) 1}
    (y z : Ioo (0 : ℝ) 1) (order : x'.val < x.val) :
    let S := DirectedSide.between u w uw
    let T := DirectedSide.between u v uv
    let U := DirectedSide.between v w vw
    ChordsCross (S.point x) (T.point y) (S.point x') (U.point z) := by
  dsimp only
  let p := sideParameter x.val
  let p' := sideParameter x'.val
  let q := sideParameter y.val
  let r := sideParameter z.val
  have pp' : p' < p := sideParameter_strictMonoOn x'.property x.property order
  have hp : p ∈ Ioo (0 : ℝ) 1 := sideParameter_mem x.property
  have hp' : p' ∈ Ioo (0 : ℝ) 1 := sideParameter_mem x'.property
  have hq : q ∈ Ioo (0 : ℝ) 1 := sideParameter_mem y.property
  have hr : r ∈ Ioo (0 : ℝ) 1 := sideParameter_mem z.property
  let a : Coordinates := (1-p,0,p)
  let a' : Coordinates := (1-q,q,0)
  let b : Coordinates := (1-p',0,p')
  let b' : Coordinates := (0,1-r,r)
  have da : determinant a a' b = q*(p'-p) := by simp [determinant,a,a',b]; ring
  have da' : determinant a a' b' = (1-p)*q*r + (1-q)*(1-r)*p := by
    simp [determinant,a,a',b']
    ring
  have db : determinant b b' a = (1-r)*(p-p') := by simp [determinant,b,b',a]; ring
  have db' : determinant b b' a' = -((1-p')*q*r + (1-q)*(1-r)*p') := by
    simp [determinant,b,b',a']
    ring
  exact chordsCross_of_corner_coordinates uv uw vw
    (second_side uw v x) (first_side uv w y) (second_side uw v x') (third_side vw u z)
    (by rw [da,da']
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq.1 (sub_neg.mpr pp'))
          (add_pos (mul_pos (mul_pos (sub_pos.mpr hp.2) hq.1) hr.1)
            (mul_pos (mul_pos (sub_pos.mpr hq.2) (sub_pos.mpr hr.2)) hp.1)))
    (by rw [db,db']
        exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr pp'))
          (neg_neg_of_pos (add_pos (mul_pos (mul_pos (sub_pos.mpr hp'.2) hq.1) hr.1)
            (mul_pos (mul_pos (sub_pos.mpr hq.2) (sub_pos.mpr hr.2)) hp'.1))))

/-- The two cuts on a face have inside sets \(\{u\}\) and
\(\{u,v\}\). When the first cut's point on \(u w\) is farther
along that side, exchanging the two points on \(u w\) is strictly
shorter. -/
theorem dist_sum_lt_of_reversed_order_on_common_side {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' : Ioo (0 : ℝ) 1}
    (y z : Ioo (0 : ℝ) 1) (order : x'.val < x.val) :
    let S := DirectedSide.between u w uw
    let T := DirectedSide.between u v uv
    let U := DirectedSide.between v w vw
    dist (S.point x') (T.point y) + dist (S.point x) (U.point z) <
      dist (S.point x) (T.point y) + dist (S.point x') (U.point z) := by
  have shorter := (chordsCross_of_reversed_order_on_common_side uv uw vw y z order).dist_sum_lt_exchange
    (between_mem uw x) (between_mem uv y)
  simpa only [add_comm] using shorter

/-- Sorting the two endpoints on each of the two sides incident to
the inside corner never increases total length. -/
theorem dist_sum_sort_from_corner {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (x x' y y' : Ioo (0 : ℝ) 1) :
    let S := DirectedSide.between u v uv
    let T := DirectedSide.between u w uw
    dist (S.point (min x x')) (T.point (min y y')) +
        dist (S.point (max x x')) (T.point (max y y')) ≤
      dist (S.point x) (T.point y) + dist (S.point x') (T.point y') := by
  dsimp only
  let S := DirectedSide.between u v uv
  let T := DirectedSide.between u w uw
  have exchange (a a' b b' : Ioo (0 : ℝ) 1) (ordered : a ≤ a') (reversed : b' ≤ b) :
      dist (S.point a) (T.point b') + dist (S.point a') (T.point b) ≤
        dist (S.point a) (T.point b) + dist (S.point a') (T.point b') := by
    rcases eq_or_lt_of_le ordered with eq | less
    · simp [eq,add_comm]
    rcases eq_or_lt_of_le reversed with eq | greater
    · simp [eq]
    exact (dist_sum_lt_of_opposite_orders_from_corner uv uw vw less greater).le
  rcases le_total x x' with hx | hx
  · rcases le_total y y' with hy | hy
    · simp [min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy]
    · simpa only [min_eq_left hx,max_eq_right hx,min_eq_right hy,max_eq_left hy] using
        exchange x x' y y' hx hy
  · rcases le_total y y' with hy | hy
    · simpa only [min_eq_right hx,max_eq_left hx,min_eq_left hy,max_eq_right hy,add_comm] using
        exchange x' x y' y hx hy
    · simp [min_eq_right hx,max_eq_left hx,min_eq_right hy,max_eq_left hy,add_comm]

theorem dist_sum_sort_from_corner_lt {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Ioo (0 : ℝ) 1}
    (opposite : (x < x' ∧ y' < y) ∨ (x' < x ∧ y < y')) :
    let S := DirectedSide.between u v uv
    let T := DirectedSide.between u w uw
    dist (S.point (min x x')) (T.point (min y y')) +
        dist (S.point (max x x')) (T.point (max y y')) <
      dist (S.point x) (T.point y) + dist (S.point x') (T.point y') := by
  dsimp only
  rcases opposite with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simpa only [min_eq_left hx.le,max_eq_right hx.le,min_eq_right hy.le,max_eq_left hy.le] using
      dist_sum_lt_of_opposite_orders_from_corner uv uw vw hx hy
  · simpa only [min_eq_right hx.le,max_eq_left hx.le,min_eq_left hy.le,max_eq_right hy.le,add_comm] using
      dist_sum_lt_of_opposite_orders_from_corner uv uw vw hx hy

private theorem reversePosition_min (x y : Ioo (0 : ℝ) 1) :
    DirectedSide.reversePosition (min x y) = max (DirectedSide.reversePosition x)
      (DirectedSide.reversePosition y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,max_eq_left ((DirectedSide.reversePosition_le_reversePosition_iff y x).2 h)]
  · rw [min_eq_right h,max_eq_right ((DirectedSide.reversePosition_le_reversePosition_iff x y).2 h)]

private theorem reversePosition_max (x y : Ioo (0 : ℝ) 1) :
    DirectedSide.reversePosition (max x y) = min (DirectedSide.reversePosition x)
      (DirectedSide.reversePosition y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h,min_eq_right ((DirectedSide.reversePosition_le_reversePosition_iff y x).2 h)]
  · rw [max_eq_left h,min_eq_left ((DirectedSide.reversePosition_le_reversePosition_iff x y).2 h)]

/-- Sorting also works when both sides are directed towards the common
outside corner. -/
theorem dist_sum_sort_towards_corner {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (x x' y y' : Ioo (0 : ℝ) 1) :
    let S := DirectedSide.between v u uv.symm
    let T := DirectedSide.between w u uw.symm
    dist (S.point (min x x')) (T.point (min y y')) +
        dist (S.point (max x x')) (T.point (max y y')) ≤
      dist (S.point x) (T.point y) + dist (S.point x') (T.point y') := by
  have forward := dist_sum_sort_from_corner uv uw vw
    (DirectedSide.reversePosition x) (DirectedSide.reversePosition x')
    (DirectedSide.reversePosition y) (DirectedSide.reversePosition y')
  dsimp only at forward ⊢
  rw [← reversePosition_max,← reversePosition_max,← reversePosition_min,← reversePosition_min] at forward
  simp only [DirectedSide.between_point_reversePosition] at forward
  simpa only [add_comm] using forward

theorem dist_sum_sort_towards_corner_lt {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Ioo (0 : ℝ) 1}
    (opposite : (x < x' ∧ y' < y) ∨ (x' < x ∧ y < y')) :
    let S := DirectedSide.between v u uv.symm
    let T := DirectedSide.between w u uw.symm
    dist (S.point (min x x')) (T.point (min y y')) +
        dist (S.point (max x x')) (T.point (max y y')) <
      dist (S.point x) (T.point y) + dist (S.point x') (T.point y') := by
  let L := DirectedSide.reversePosition
  have reversed : (L x < L x' ∧ L y' < L y) ∨ (L x' < L x ∧ L y < L y') := by
    simpa only [L,DirectedSide.reversePosition_lt_reversePosition_iff,or_comm] using opposite
  have forward := dist_sum_sort_from_corner_lt uv uw vw reversed
  dsimp only [L] at forward ⊢
  rw [← reversePosition_max,← reversePosition_max,← reversePosition_min,← reversePosition_min] at forward
  simp only [DirectedSide.between_point_reversePosition] at forward
  simpa only [add_comm] using forward

/-- The common side of two nested, distinct mixed colourings receives
its first endpoint in the intersection and its last endpoint in the union. -/
theorem dist_sum_sort_on_common_side {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (x x' y z : Ioo (0 : ℝ) 1) :
    let S := DirectedSide.between u w uw
    let T := DirectedSide.between u v uv
    let U := DirectedSide.between v w vw
    dist (S.point (min x x')) (T.point y) + dist (S.point (max x x')) (U.point z) ≤
      dist (S.point x) (T.point y) + dist (S.point x') (U.point z) := by
  dsimp only
  by_cases order : x ≤ x'
  · simp [min_eq_left order,max_eq_right order]
  · have opposite := lt_of_not_ge order
    simpa only [min_eq_right opposite.le,max_eq_left opposite.le] using
      (dist_sum_lt_of_reversed_order_on_common_side uv uw vw y z opposite).le


theorem chordSideProduct_neg_of_transverse_meeting (a a' b b' : ℍ) {t u : ℝ}
    (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (meet : blend t (coordinates a) (coordinates a') = blend u (coordinates b) (coordinates b'))
    (hne : determinant (coordinates a) (coordinates a') (coordinates b') ≠ 0) :
    chordSideProduct a a' b b' < 0 :=
  (opposite_sides_of_blend_eq _ _ _ _ ht hu meet hne).1


theorem ChordsCross.of_transverse_meeting {a a' b b' : ℍ} {t u : ℝ}
    (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (meet : blend t (coordinates a) (coordinates a') = blend u (coordinates b) (coordinates b'))
    (hne : determinant (coordinates a) (coordinates a') (coordinates b') ≠ 0) :
    ChordsCross a a' b b' :=
  opposite_sides_of_blend_eq _ _ _ _ ht hu meet hne

theorem ChordsCross.exists_transverse_meeting {a a' b b' : ℍ} (cross : ChordsCross a a' b b') :
    ∃ t u : ℝ, t ∈ Ioo 0 1 ∧ u ∈ Ioo 0 1 ∧
      blend t (coordinates a) (coordinates a') = blend u (coordinates b) (coordinates b') ∧
      determinant (coordinates a) (coordinates a') (coordinates b') ≠ 0 := by
  obtain ⟨t,u,ht,hu,meet⟩ := exists_blend_eq_of_opposite_sides _ _ _ _
    (total_coordinates a) (total_coordinates a') (total_coordinates b) (total_coordinates b')
    cross.1 cross.2
  exact ⟨t,u,ht,hu,meet,fun zero => cross.1.not_ge (by simp [chordSideProduct,zero])⟩

theorem ChordsCross.symm {a a' b b' : ℍ} (h : ChordsCross a a' b b') :
    ChordsCross b b' a a' := ⟨h.2,h.1⟩

theorem ChordsCross.reverse_first {a a' b b' : ℍ} (h : ChordsCross a a' b b') :
    ChordsCross a' a b b' := by
  unfold ChordsCross chordSideProduct at *
  have swap (x y z : Coordinates) : determinant y x z = -determinant x y z := by
    unfold determinant
    ring
  rw [swap (coordinates a) (coordinates a') (coordinates b),
    swap (coordinates a) (coordinates a') (coordinates b'),neg_mul_neg,
    mul_comm (determinant (coordinates b) (coordinates b') (coordinates a'))]
  exact h

theorem ChordsCross.reverse_second {a a' b b' : ℍ} (h : ChordsCross a a' b b') :
    ChordsCross a a' b' b := h.symm.reverse_first.symm

private theorem sideProduct_cornerFrame_neg {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Coordinates}
    (h : determinant (cornerFrame u v w x) (cornerFrame u v w x') (cornerFrame u v w y) *
      determinant (cornerFrame u v w x) (cornerFrame u v w x') (cornerFrame u v w y') < 0) :
    determinant x x' y * determinant x x' y' < 0 := by
  rw [determinant_cornerFrame,determinant_cornerFrame] at h
  let volume := determinant (corner u) (corner v) (corner w)
  have h' : volume ^ 2 * (determinant x x' y * determinant x x' y') < 0 := by
    convert h using 1 <;> unfold volume <;> ring
  by_contra! nonnegative
  exact h'.not_ge (mul_nonneg (sq_nonneg volume) nonnegative)

/-- A strict projective crossing across two sides directed away from
one corner forces opposite endpoint orders. -/
theorem opposite_orders_from_corner_of_sideProduct_neg {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Ioo (0 : ℝ) 1}
    (cross : chordSideProduct ((DirectedSide.between u v uv).point x)
      ((DirectedSide.between u w uw).point y) ((DirectedSide.between u v uv).point x')
      ((DirectedSide.between u w uw).point y') < 0) :
    (x < x' ∧ y' < y) ∨ (x' < x ∧ y < y') := by
  unfold chordSideProduct at cross
  rw [first_side uv w x,second_side uw v y,first_side uv w x',second_side uw v y'] at cross
  have test := sideProduct_cornerFrame_neg uv uw vw cross
  let p := sideParameter x.val
  let p' := sideParameter x'.val
  let q := sideParameter y.val
  let q' := sideParameter y'.val
  let a : Coordinates := (1-p,p,0)
  let a' : Coordinates := (1-q,0,q)
  let b : Coordinates := (1-p',p',0)
  let b' : Coordinates := (1-q',0,q')
  change determinant a a' b * determinant a a' b' < 0 at test
  have across : (p*q)*((p-p')*(q-q')) < 0 := by
    convert test using 1 <;> simp [determinant,a,a',b,b'] <;> ring
  have positive : 0 < p*q := mul_pos (sideParameter_mem x.property).1 (sideParameter_mem y.property).1
  have opposite : (p-p')*(q-q') < 0 := by
    by_contra! bad
    exact across.not_ge (mul_nonneg positive.le bad)
  rcases (mul_neg_iff.mp opposite) with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Or.inr ⟨(sideParameter_lt_sideParameter_iff x'.property x.property).mp (sub_pos.mp hx),
      (sideParameter_lt_sideParameter_iff y.property y'.property).mp (sub_neg.mp hy)⟩
  · exact Or.inl ⟨(sideParameter_lt_sideParameter_iff x.property x'.property).mp (sub_neg.mp hx),
      (sideParameter_lt_sideParameter_iff y'.property y.property).mp (sub_pos.mp hy)⟩

theorem opposite_orders_towards_corner_of_sideProduct_neg {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y y' : Ioo (0 : ℝ) 1}
    (cross : chordSideProduct ((DirectedSide.between v u uv.symm).point x)
      ((DirectedSide.between w u uw.symm).point y) ((DirectedSide.between v u uv.symm).point x')
      ((DirectedSide.between w u uw.symm).point y') < 0) :
    (x < x' ∧ y' < y) ∨ (x' < x ∧ y < y') := by
  let R := DirectedSide.reversePosition
  have rev : chordSideProduct ((DirectedSide.between u v uv).point (R x))
      ((DirectedSide.between u w uw).point (R y)) ((DirectedSide.between u v uv).point (R x'))
      ((DirectedSide.between u w uw).point (R y')) < 0 := by
    simpa only [R,DirectedSide.between_point_reversePosition] using cross
  simpa only [R,DirectedSide.reversePosition_lt_reversePosition_iff,or_comm] using
    opposite_orders_from_corner_of_sideProduct_neg uv uw vw rev

theorem reversed_order_on_common_side_of_sideProduct_neg {u v w : Corner}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {x x' y z : Ioo (0 : ℝ) 1}
    (cross : chordSideProduct ((DirectedSide.between u w uw).point x)
      ((DirectedSide.between u v uv).point y) ((DirectedSide.between u w uw).point x')
      ((DirectedSide.between v w vw).point z) < 0) :
    x' < x := by
  unfold chordSideProduct at cross
  rw [second_side uw v x,first_side uv w y,second_side uw v x',third_side vw u z] at cross
  have test := sideProduct_cornerFrame_neg uv uw vw cross
  let p := sideParameter x.val
  let p' := sideParameter x'.val
  let q := sideParameter y.val
  let r := sideParameter z.val
  have hp : p ∈ Ioo (0 : ℝ) 1 := sideParameter_mem x.property
  have hq : q ∈ Ioo (0 : ℝ) 1 := sideParameter_mem y.property
  have hr : r ∈ Ioo (0 : ℝ) 1 := sideParameter_mem z.property
  let a : Coordinates := (1-p,0,p)
  let a' : Coordinates := (1-q,q,0)
  let b : Coordinates := (1-p',0,p')
  let b' : Coordinates := (0,1-r,r)
  change determinant a a' b * determinant a a' b' < 0 at test
  have da : determinant a a' b = q*(p'-p) := by simp [determinant,a,a',b]; ring
  have da' : determinant a a' b' = (1-p)*q*r + (1-q)*(1-r)*p := by simp [determinant,a,a',b']; ring
  rw [da,da'] at test
  apply (sideParameter_lt_sideParameter_iff x'.property x.property).mp
  by_contra! nonnegative
  apply test.not_ge
  exact mul_nonneg (mul_nonneg hq.1.le (sub_nonneg.mpr nonnegative))
    (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) hq.1.le) hr.1.le)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr hr.2.le)) hp.1.le))

end
end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_lt_of_opposite_orders_from_corner
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_lt_of_reversed_order_on_common_side
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_sort_from_corner
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_sort_towards_corner
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_sort_on_common_side
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_sort_from_corner_lt
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.dist_sum_sort_towards_corner_lt
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.opposite_orders_from_corner_of_sideProduct_neg
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.reversed_order_on_common_side_of_sideProduct_neg
