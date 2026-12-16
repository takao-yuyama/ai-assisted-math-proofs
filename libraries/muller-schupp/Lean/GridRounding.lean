import Std

/-!
Four-endpoint estimates for one integer coordinate of the central grid.
Positions are read cyclically on a finite walk cut at a minimum. The endpoint
errors may equal the scale, as happens inside a negative staircase step.
-/

namespace MullerSchupp.GridRounding

/-- The signed quantity lies in the closed interval from `-e` to `e`. -/
def Within (e x : Int) : Prop := -e ≤ x ∧ x ≤ e

/-- The two unoriented segment lengths differ by at most `e`. -/
def LengthsClose (e x y : Int) : Prop :=
  Within e ((x.natAbs : Int) - (y.natAbs : Int))

private theorem orientation {x y e : Int} (h : LengthsClose e x y) :
    Within e (x - y) ∨ Within e (x + y) := by
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy <;>
    unfold LengthsClose Within at * <;> omega

/-- Almost equal opposite side lengths force a small signed sum or two short diagonals. -/
theorem opposite_sides {a b c d e : Int}
    (h₁ : LengthsClose e (b - a) (d - c)) (h₂ : LengthsClose e (c - b) (a - d)) :
    Within e (b - a + d - c) ∨ (Within e (a - c) ∧ Within e (b - d)) := by
  rcases orientation h₁ with h | h <;> rcases orientation h₂ with h' | h' <;>
    unfold Within at * <;> omega

/-- The closed intervals spanned by the two diagonals intersect. -/
def DiagonalsMeet (a b c d : Int) : Prop :=
  min a c ≤ max b d ∧ min b d ≤ max a c

/-- Starting at a minimum, the coordinate rises weakly, then falls weakly. -/
def OnePeakOn (f : Nat → Int) (peak last : Nat) : Prop :=
  peak ≤ last ∧
  (∀ i j, i ≤ j → j ≤ peak → f i ≤ f j) ∧
  (∀ i j, peak ≤ i → i ≤ j → j ≤ last → f j ≤ f i)

def InOrder (last i j k l : Nat) : Prop := i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ last

/-- A change of the cut in a traversal may rotate the four positions. -/
def InCyclicOrder (last i j k l : Nat) : Prop :=
  InOrder last i j k l ∨ InOrder last j k l i ∨
  InOrder last k l i j ∨ InOrder last l i j k

private theorem ordered_diagonals_meet {f : Nat → Int} {peak last i j k l : Nat}
    (walk : OnePeakOn f peak last) (order : InOrder last i j k l) :
    DiagonalsMeet (f i) (f j) (f k) (f l) := by
  obtain ⟨_, rise, fall⟩ := walk
  obtain ⟨hij, hjk, hkl, hl⟩ := order
  have first : f i ≤ f j ∨ f k ≤ f j := by
    by_cases h : j ≤ peak
    · exact Or.inl (rise i j hij h)
    · exact Or.inr (fall j k (by omega) hjk (by omega))
  have second : f j ≤ f k ∨ f l ≤ f k := by
    by_cases h : k ≤ peak
    · exact Or.inl (rise j k hjk h)
    · exact Or.inr (fall k l (by omega) hkl hl)
  unfold DiagonalsMeet
  omega

private theorem rotate_meet {a b c d : Int}
    (h : DiagonalsMeet b c d a) : DiagonalsMeet a b c d := by
  unfold DiagonalsMeet at *
  omega

theorem unimodal_diagonals_meet {f : Nat → Int} {peak last i j k l : Nat}
    (walk : OnePeakOn f peak last) (order : InCyclicOrder last i j k l) :
    DiagonalsMeet (f i) (f j) (f k) (f l) := by
  rcases order with h | h | h | h
  · exact ordered_diagonals_meet walk h
  · exact rotate_meet (ordered_diagonals_meet walk h)
  · exact rotate_meet (rotate_meet (ordered_diagonals_meet walk h))
  · exact rotate_meet (rotate_meet (rotate_meet (ordered_diagonals_meet walk h)))

theorem signed_bound {a b c d e : Int}
    (h₁ : LengthsClose e (b - a) (d - c)) (h₂ : LengthsClose e (c - b) (a - d))
    (meet : DiagonalsMeet a b c d) : Within e (b - a + d - c) := by
  unfold LengthsClose Within DiagonalsMeet at *
  rcases Int.natAbs_eq (b - a) with h | h <;>
    rcases Int.natAbs_eq (d - c) with h' | h' <;>
    rcases Int.natAbs_eq (c - b) with h'' | h'' <;>
    rcases Int.natAbs_eq (a - d) with h''' | h''' <;> omega

private theorem within_iff_magnitude {e x : Int} :
    Within e x ↔ (x.natAbs : Int) ≤ e := by
  rcases Int.natAbs_eq x with h | h <;> unfold Within <;> omega

/-- The absolute difference of two unoriented segment lengths. -/
def sideGap (x y : Int) : Int := (((x.natAbs : Int) - (y.natAbs : Int)).natAbs : Int)

private theorem gap_le_signed (x y : Int) : sideGap x y ≤ ((x + y).natAbs : Int) := by
  apply within_iff_magnitude.mp
  unfold Within
  rcases Int.natAbs_eq x with h | h <;> rcases Int.natAbs_eq y with h' | h' <;>
    rcases Int.natAbs_eq (x+y) with h'' | h'' <;> omega

/-- On intersecting diagonal intervals the larger unoriented gap measures the
signed sum exactly. -/
theorem opposite_gap_identity {a b c d : Int} (meet : DiagonalsMeet a b c d) :
    max (sideGap (b - a) (d - c)) (sideGap (c - b) (a - d)) =
      ((b - a + d - c).natAbs : Int) := by
  let e := max (sideGap (b - a) (d - c)) (sideGap (c - b) (a - d))
  have h₁ : LengthsClose e (b - a) (d - c) :=
    within_iff_magnitude.mpr (Int.le_max_left _ _)
  have h₂ : LengthsClose e (c - b) (a - d) :=
    within_iff_magnitude.mpr (Int.le_max_right _ _)
  have lower := within_iff_magnitude.mp (signed_bound h₁ h₂ meet)
  have upper₁ := gap_le_signed (b-a) (d-c)
  have upper₂ := gap_le_signed (c-b) (a-d)
  have first : (b-a)+(d-c) = b-a+d-c := by omega
  have second : (c-b)+(a-d) = -(b-a+d-c) := by omega
  rw [first] at upper₁
  rw [second, Int.natAbs_neg] at upper₂
  dsimp only [e] at lower
  omega

/-- Scaled coarse coordinate subtracted from the fine coordinate. -/
def OneSidedError (scale fine coarse : Int) : Prop :=
  0 ≤ fine - scale * coarse ∧ fine - scale * coarse ≤ scale

/-- Offset zero is an original boundary. Inside a letter, the choice of its
start or end is shared by both coordinates. -/
def coarseBoundary (toEnd : Nat → Bool) (cell offset : Nat) : Nat :=
  if offset = 0 then cell else if toEnd cell then cell + 1 else cell

private theorem boundary_in_cell (toEnd : Nat → Bool) (i o : Nat) :
    i ≤ coarseBoundary toEnd i o ∧ coarseBoundary toEnd i o ≤ i + 1 := by
  unfold coarseBoundary
  split
  · omega
  · split <;> omega

theorem boundary_monotone (toEnd : Nat → Bool) {i j o p : Nat}
    (ordered : i < j ∨ (i = j ∧ o ≤ p)) :
    coarseBoundary toEnd i o ≤ coarseBoundary toEnd j p := by
  rcases ordered with earlier | ⟨rfl, same⟩
  · have left := boundary_in_cell toEnd i o
    have right := boundary_in_cell toEnd j p
    omega
  · by_cases start : o = 0
    · simpa [coarseBoundary, start] using (boundary_in_cell toEnd i p).1
    · have later : p ≠ 0 := by omega
      simp [coarseBoundary, start, later]

/-- A terminal contributing one fine step contributes at most one coarse letter. -/
theorem boundary_single_step (toEnd : Nat → Bool) {i j o p : Nat}
    (step : (j = i ∧ p = o + 1) ∨ (j = i + 1 ∧ p = 0)) :
    coarseBoundary toEnd i o ≤ coarseBoundary toEnd j p ∧
    coarseBoundary toEnd j p ≤ coarseBoundary toEnd i o + 1 := by
  rcases step with ⟨hj, hp⟩ | ⟨hj, hp⟩
  · subst j
    subst p
    have h := boundary_monotone toEnd (i := i) (j := i) (o := o) (p := o+1)
      (Or.inr ⟨rfl, by omega⟩)
    have left := boundary_in_cell toEnd i o
    have right := boundary_in_cell toEnd i (o+1)
    omega
  · subst j
    subst p
    have left := boundary_in_cell toEnd i o
    have right : coarseBoundary toEnd (i+1) 0 = i+1 := rfl
    omega

/-- On a staircase cell the fine point stays between its two scaled endpoints.
The coarse displacement is zero or one in the indicated direction. An exact
boundary uses its own coordinate. -/
theorem cell_rounding_error (v : Nat → Int) (toEnd : Nat → Bool) {i o : Nat}
    {scale x : Int} (hs : 0 ≤ scale)
    (atStart : o = 0 → x = scale * v i)
    (descending : toEnd i = true →
      v i ≤ v (i+1) + 1 ∧ scale * v (i+1) ≤ x ∧ x ≤ scale * v i)
    (ascending : toEnd i = false →
      v (i+1) ≤ v i + 1 ∧ scale * v i ≤ x ∧ x ≤ scale * v (i+1)) :
    OneSidedError scale x (v (coarseBoundary toEnd i o)) := by
  unfold OneSidedError coarseBoundary
  by_cases edge : o = 0
  · simp [edge, atStart edge, hs]
  · cases direction : toEnd i with
    | false =>
      obtain ⟨size, low, high⟩ := ascending direction
      have length := Int.mul_le_mul_of_nonneg_left size hs
      simp only [Int.mul_add, Int.mul_one] at length
      simp [edge]
      omega
    | true =>
      obtain ⟨size, low, high⟩ := descending direction
      have length := Int.mul_le_mul_of_nonneg_left size hs
      simp only [Int.mul_add, Int.mul_one] at length
      simp [edge]
      omega

/-- A signed sum strictly smaller than one scale rounds to at most two coarse units. -/
theorem rounded_signed_bound {a b c d A B C D scale : Int}
    (scale_pos : 0 < scale)
    (raw : -scale < b - a + d - c ∧ b - a + d - c < scale)
    (ha : OneSidedError scale a A) (hb : OneSidedError scale b B)
    (hc : OneSidedError scale c C) (hd : OneSidedError scale d D) :
    Within 2 (B - A + D - C) := by
  unfold OneSidedError at *
  have lower : scale * (-3) < scale * (B - A + D - C) := by
    simp only [Int.mul_sub, Int.mul_add]
    omega
  have upper : scale * (B - A + D - C) < scale * 3 := by
    simp only [Int.mul_sub, Int.mul_add]
    omega
  have low := (Int.mul_lt_mul_left scale_pos).mp lower
  have high := (Int.mul_lt_mul_left scale_pos).mp upper
  unfold Within
  omega

/-- One coordinate of one four-endpoint node, including a cyclic change of cut. -/
theorem grid_coordinate_bound {f : Nat → Int} {peak last i j k l : Nat}
    {A B C D e scale : Int}
    (walk : OnePeakOn f peak last) (order : InCyclicOrder last i j k l)
    (e_nonneg : 0 ≤ e) (separation : e < scale)
    (h₁ : LengthsClose e (f j - f i) (f l - f k))
    (h₂ : LengthsClose e (f k - f j) (f i - f l))
    (ha : OneSidedError scale (f i) A) (hb : OneSidedError scale (f j) B)
    (hc : OneSidedError scale (f k) C) (hd : OneSidedError scale (f l) D) :
    Within 2 (B - A + D - C) := by
  have bound := signed_bound h₁ h₂ (unimodal_diagonals_meet walk order)
  apply rounded_signed_bound (by omega) _ ha hb hc hd
  unfold Within at bound
  omega

end MullerSchupp.GridRounding

