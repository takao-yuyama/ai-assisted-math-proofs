import KanazawaSalvati.RankThree.Curve
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-! Elementary geometry of the square with four affine sides in the maximum
norm. The side clock has period four; the public square has period seven to
match the grammar's digitization. -/

namespace WellNestedWordProblem.MCFG.FiniteRank.Polygon

open WellNestedWordProblem.MCFG.RankThree Set

/-- Alternating area of an ordered pair of vectors. -/
def det (p v : Plane) : ℝ := p.1*v.2 - p.2*v.1

private def index (k : ℤ) : Fin 4 := (k : ZMod 4)

private theorem index_add (i j : ℤ) : index (i+j) = index i + index j :=
  (Int.cast_add i j : ((i+j:ℤ) : ZMod 4) = _ )

private def rot (i : Fin 4) (p : Plane) : Plane :=
  match i with
  | 0 => p
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | _ => (p.2, -p.1)

private theorem rot_one (p : Plane) : rot 1 p = (-p.2,p.1) := rfl
private theorem rot_two (p : Plane) : rot 2 p = (-p.1,-p.2) := rfl

private theorem rot_add (i j : Fin 4) (p : Plane) :
    rot (i+j) p = rot i (rot j p) := by
  fin_cases i <;> fin_cases j <;> simp [rot]

private theorem norm_rot (i : Fin 4) (p : Plane) : ‖rot i p‖ = ‖p‖ := by
  fin_cases i <;> simp [rot,Prod.norm_def,max_comm]

private theorem rot_sub (i : Fin 4) (p v : Plane) : rot i (p-v) = rot i p - rot i v := by
  fin_cases i <;> ext <;> simp [rot] <;> ring

private theorem det_rot (i : Fin 4) (p v : Plane) : det (rot i p) (rot i v) = det p v := by
  fin_cases i <;> simp [rot,det] <;> ring

private def side (t : ℝ) : Plane := (1,2*t-1)

/-- One unit of time per side, starting at the lower right corner. -/
noncomputable def boundary (t : ℝ) : Plane := rot (index ⌊t⌋) (side (Int.fract t))

private theorem shift (k : ℤ) (t : ℝ) : boundary (k+t) = rot (index k) (boundary t) := by
  simp only [boundary,Int.floor_intCast_add,Int.fract_intCast_add,index_add,rot_add]

private theorem first_side {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : boundary t = side t := by
  rcases ht.2.eq_or_lt with rfl | h
  · norm_num [boundary,Int.fract,side,show index 1 = 1 from rfl,rot_one]
  · rw [boundary,Int.floor_eq_zero_iff.mpr ⟨ht.1,h⟩,Int.fract_eq_self.mpr ⟨ht.1,h⟩]
    rfl

private theorem second_side {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    boundary t = (3-2*t,1) := by
  have he : t = (1:ℤ) + (t-1) := by push_cast; ring
  conv_lhs => rw [he, shift, first_side (show t-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)]
  rw [show index 1 = 1 from rfl,rot_one]
  ext <;> simp [side]
  ring

private theorem third_side {t : ℝ} (ht : t ∈ Icc (2:ℝ) 3) :
    boundary t = (-1,5-2*t) := by
  have he : t = (2:ℤ) + (t-2) := by push_cast; ring
  conv_lhs => rw [he, shift, first_side (show t-2 ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)]
  rw [show index 2 = 2 from rfl,rot_two]
  ext <;> simp [side]
  ring

theorem norm_boundary (t : ℝ) : ‖boundary t‖ = 1 := by
  rw [boundary, norm_rot]
  change max |(1:ℝ)| |2*Int.fract t-1| = 1
  rw [abs_one, max_eq_left]
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg t],by linarith [Int.fract_lt_one t]⟩

/-- Moving the initial point into the first side rotates the whole trajectory
by a single quarter-turn multiple. This also covers arcs across the seam. -/
private theorem move_origin (a d : ℝ) :
    boundary (a+d) = rot (index ⌊a⌋) (boundary (Int.fract a+d)) := by
  rw [← shift, ← add_assoc, Int.floor_add_fract]

private theorem chart_chord {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (hb : b ≤ a+2) : b-a ≤ ‖boundary b-boundary a‖ := by
  rw [first_side ha]
  by_cases h : b ≤ 1
  · rw [first_side ⟨ha.1.trans hab,h⟩]
    change b-a ≤ max |1-1| |(2*b-1)-(2*a-1)|
    exact le_trans (by linarith [le_abs_self ((2*b-1)-(2*a-1))]) (le_max_right _ _)
  by_cases h' : b ≤ 2
  · rw [second_side ⟨le_of_not_ge h,h'⟩]
    change b-a ≤ max |(3-2*b)-1| |1-(2*a-1)|
    have hx := neg_le_abs ((3-2*b)-1)
    have hy := le_abs_self (1-(2*a-1))
    linarith [le_max_left |(3-2*b)-1| |1-(2*a-1)|,le_max_right |(3-2*b)-1| |1-(2*a-1)|]
  · rw [third_side ⟨le_of_not_ge h',by linarith [ha.2]⟩]
    change b-a ≤ max |(-1:ℝ)-1| |(5-2*b)-(2*a-1)|
    exact le_trans (by norm_num; linarith) (le_max_left _ _)

private theorem chart_det {a u v ρ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hau : a ≤ u)
    (huv : u ≤ v) (hv : v ≤ a+ρ) (hρ : ρ ≤ 1) :
    (2-4*ρ)*(v-u) ≤ det (boundary a) (boundary v - boundary u) := by
  rw [first_side ha]
  have hρ₀ : 0 ≤ ρ := by linarith
  have rhs (x y : ℝ) : det (side a) (side y - side x) = 2*(y-x) := by
    change 1*((2*y-1)-(2*x-1)) - (2*a-1)*(1-1) = _
    ring
  have top (x y : ℝ) : det (side a) ((3-2*y,1)-(3-2*x,1)) = 2*(2*a-1)*(y-x) := by
    change 1*(1-1) - (2*a-1)*((3-2*y)-(3-2*x)) = _
    ring
  have hright {x y : ℝ} (h : x ≤ y) : (2-4*ρ)*(y-x) ≤ 2*(y-x) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)
  have htop {x y : ℝ} (h : x ≤ y) (hw : 1 ≤ a+ρ) :
      (2-4*ρ)*(y-x) ≤ 2*(2*a-1)*(y-x) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)
  by_cases h : v ≤ 1
  · rw [first_side ⟨ha.1.trans (hau.trans huv),h⟩,first_side ⟨ha.1.trans hau,huv.trans h⟩,rhs]
    exact hright huv
  have hv' : v ∈ Icc (1:ℝ) 2 := ⟨le_of_not_ge h,by linarith [ha.2]⟩
  rw [second_side hv']
  by_cases h' : 1 ≤ u
  · rw [second_side ⟨h',huv.trans hv'.2⟩,top]
    exact htop huv (hv'.1.trans hv)
  · rw [first_side ⟨ha.1.trans hau,le_of_not_ge h'⟩]
    change _ ≤ 1*(1-(2*u-1))-(2*a-1)*((3-2*v)-1)
    linarith only [hright (le_of_not_ge h'),htop hv'.1 (hv'.1.trans hv)]

theorem boundary_chord {a d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 2) :
    d ≤ ‖boundary (a+d)-boundary a‖ := by
  rw [move_origin a d, show boundary a = rot (index ⌊a⌋) (boundary (Int.fract a)) by
    simpa using move_origin a 0, ←rot_sub,norm_rot]
  simpa using chart_chord (a := Int.fract a) (b := Int.fract a+d)
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ (by linarith) (by linarith)

/-- Every fragment of a short arc has positive projection onto the same
linear functional, including arcs that turn a corner. -/
theorem boundary_projection {a u v ρ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ ρ) (hρ : ρ ≤ 1) :
    (2-4*ρ)*(v-u) ≤ det (boundary a) (boundary (a+v)-boundary (a+u)) := by
  rw [move_origin a v,move_origin a u,show boundary a = rot (index ⌊a⌋) (boundary (Int.fract a)) by
    simpa using move_origin a 0,←rot_sub,det_rot]
  simpa only [add_sub_add_left_eq_sub] using chart_det (a := Int.fract a)
    (u := Int.fract a+u) (v := Int.fract a+v) (ρ := ρ)
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ (by linarith) (by linarith) (by linarith) hρ

private theorem chart_lip {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hab : a ≤ b) (hb : b ≤ a+1) :
    ‖boundary b-boundary a‖ ≤ 2*(b-a) := by
  rw [first_side ha]
  by_cases h : b ≤ 1
  · rw [first_side ⟨ha.1.trans hab,h⟩]
    change max |(1:ℝ)-1| |(2*b-1)-(2*a-1)| ≤ _
    exact max_le (by norm_num; linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [second_side ⟨le_of_not_ge h,by linarith [ha.2]⟩]
    change max |(3-2*b)-1| |1-(2*a-1)| ≤ _
    exact max_le (abs_le.mpr ⟨by linarith [ha.2],by linarith⟩)
      (abs_le.mpr ⟨by linarith [ha.2],by linarith⟩)

theorem boundary_lip (x y : ℝ) : ‖boundary x-boundary y‖ ≤ 2*|x-y| := by
  wlog h : y ≤ x generalizing x y
  · simpa only [norm_sub_rev (boundary y),abs_sub_comm y] using this y x (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases hd : x-y ≤ 1
  · let d := x-y
    have hx : x = y+d := by dsimp [d]; ring
    conv_lhs => rw [hx,move_origin y d,show boundary y = rot (index ⌊y⌋) (boundary (Int.fract y)) by
      simpa using move_origin y 0,←rot_sub,norm_rot]
    simpa [d] using chart_lip (a := Int.fract y) (b := Int.fract y+d)
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ (by dsimp [d]; linarith) (by dsimp [d]; linarith)
  · calc
      _ ≤ ‖boundary x‖+‖boundary y‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_boundary,norm_boundary]; linarith

noncomputable def square (t : ℝ) : Plane := boundary (4*t/7)

theorem square_periodic : Function.Periodic square 7 := by
  intro t
  unfold square
  rw [show 4*(t+7)/7 = (4:ℤ) + 4*t/7 by push_cast; ring,shift]
  rfl

theorem norm_square (t : ℝ) : ‖square t‖ = 1 := norm_boundary _

/-- A square chord controls the shorter parameter distance. -/
theorem square_chord {a d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 7/2) :
    4*d/7 ≤ ‖square (a+d)-square a‖ := by
  simpa only [square,mul_add,add_div] using boundary_chord
    (a := 4*a/7) (d := 4*d/7) (by positivity) (by linarith)

/-- All pieces of an arc of duration at most 7/16 can be measured
by its initial determinant, with a fixed positive gain. -/
theorem square_projection {a u v ρ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ ρ) (hρ : ρ ≤ 7/16) :
    4/7*(v-u) ≤ det (square a) (square (a+v)-square (a+u)) := by
  have h := boundary_projection (a := 4*a/7) (u := 4*u/7) (v := 4*v/7) (ρ := 4*ρ/7)
    (by positivity) (by linarith) (by linarith) (by linarith)
  simpa only [square,mul_add,add_div] using
    (show 4/7*(v-u) ≤ _ from le_trans (by
      have := mul_nonneg (by linarith : 0 ≤ 1-16*ρ/7) (sub_nonneg.mpr huv)
      nlinarith) h)

theorem square_lip (x y : ℝ) : ‖square x-square y‖ ≤ 8/7*|x-y| := by
  have h := boundary_lip (4*x/7) (4*y/7)
  rw [show 4*x/7-4*y/7 = 4/7*(x-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/7)] at h
  change ‖boundary (4*x/7)-boundary (4*y/7)‖ ≤ _
  linarith

def projection (p : Plane) : Plane →+ ℝ where
  toFun := det p
  map_zero' := by simp [det]
  map_add' x y := by simp [det]; ring

theorem abs_det_le (p v : Plane) : |det p v| ≤ 2*‖p‖*‖v‖ := by
  have a := mul_le_mul (le_max_left |p.1| |p.2|) (le_max_right |v.1| |v.2|)
    (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have b := mul_le_mul (le_max_right |p.1| |p.2|) (le_max_left |v.1| |v.2|)
    (abs_nonneg _) ((abs_nonneg _).trans (le_max_right _ _))
  rw [← abs_mul] at a b
  change |p.1*v.2-p.2*v.1| ≤ 2*max |p.1| |p.2| * max |v.1| |v.2|
  linarith [abs_sub (p.1*v.2) (p.2*v.1)]

/-- A common projection controls every subinterval lying on either side of
its center, even when that subinterval crosses a square vertex. -/
theorem square_projection_centered {a s t ρ : ℝ} (hs : |s-a| ≤ ρ) (ht : |t-a| ≤ ρ)
    (hst : s ≤ t) (hρ : ρ ≤ 1/64) :
    3/8*(t-s) ≤ det (square a) (square t-square s) := by
  have hts : t-s ≤ 7/16 := by linarith [(abs_le.mp hs).1,(abs_le.mp ht).2]
  have h := square_projection (a := s) (u := 0) (v := t-s) (ρ := t-s)
    le_rfl (sub_nonneg.mpr hst) le_rfl hts
  simp only [add_zero,add_sub_cancel,sub_zero] at h
  have he : det (square a) (square t-square s) =
      det (square s) (square t-square s)+det (square a-square s) (square t-square s) := by
    simp [det]; ring
  have hn := square_lip a s
  rw [abs_sub_comm a s] at hn
  have hv := square_lip t s
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hv
  have ha : ‖square a-square s‖ ≤ 1/32 := by linarith
  have err := (abs_det_le (square a-square s) (square t-square s)).trans
    (mul_le_mul (show 2*‖square a-square s‖ ≤ 1/16 by linarith) hv (norm_nonneg _) (by norm_num))
  rw [he]; linarith [(abs_le.mp err).1]

/-- On each quarter of a turn the coefficients are those of an affine side
rotated through a multiple of a right angle. The formula includes both ends. -/
theorem square_side_affine (k : ℤ) : ∃ m b : Plane, ∀ t : ℝ,
    7*(k:ℝ)/4 ≤ t → t ≤ 7*((k:ℝ)+1)/4 → square t = t • m + b := by
  have linear (i : Fin 4) (t : ℝ) (m b : Plane) :
      rot i (t • m+b) = t • rot i m + rot i b := by
    fin_cases i <;> ext <;> simp [rot] <;> ring
  let m : Plane := (0,8/7)
  let b : Plane := (1,-2*(k:ℝ)-1)
  refine ⟨rot (index k) m,rot (index k) b,fun t hlo hhi => ?_⟩
  unfold square
  rw [show 4*t/7 = (k:ℝ)+(4*t/7-k) by ring, shift, first_side
    (show 4*t/7-k ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩), ←linear]
  congr 1
  ext <;> simp [side,m,b]
  ring

theorem continuous_square : Continuous square :=
  (LipschitzWith.of_dist_le_mul (K := ⟨8/7,by norm_num⟩) square_lip).continuous

theorem square_simple {a b : ℝ} (hab : a < b) (hu : b-a < 7) : square a ≠ square b := by
  intro he
  by_cases h : b-a ≤ 7/2
  · have hh := square_chord (a := a) (d := b-a) (sub_nonneg.mpr hab.le) h
    rw [add_sub_cancel,he,sub_self,norm_zero] at hh
    linarith
  · have hh := square_chord (a := b) (d := 7-(b-a)) (by linarith) (by linarith)
    rw [show b+(7-(b-a)) = a+7 by ring,square_periodic,he,sub_self,norm_zero] at hh
    linarith

/-- The square at a rational reading time has rational coordinates, on every
period. The fractional part just subtracts an integral number of sides. -/
theorem square_rational (t : ℚ) :
    (∃ x : ℚ, (x:ℝ) = (square t).1) ∧ (∃ y : ℚ, (y:ℝ) = (square t).2) := by
  let k : ℤ := ⌊4*(t:ℝ)/7⌋
  let u : ℚ := 2*(4*t/7-k)-1
  have he : (u:ℝ) = 2*Int.fract (4*(t:ℝ)/7)-1 := by
    unfold u k Int.fract
    push_cast
    rfl
  have hs : square t = rot (index k) (1,(u:ℝ)) := by rw [he]; rfl
  rw [hs]
  generalize index k = i
  fin_cases i <;> simp only [rot]
  · exact ⟨⟨1,by norm_num⟩,⟨u,rfl⟩⟩
  · exact ⟨⟨-u,by simp⟩,⟨1,by norm_num⟩⟩
  · exact ⟨⟨-1,by norm_num⟩,⟨-u,by simp⟩⟩
  · exact ⟨⟨u,rfl⟩,⟨-1,by norm_num⟩⟩

end WellNestedWordProblem.MCFG.FiniteRank.Polygon
