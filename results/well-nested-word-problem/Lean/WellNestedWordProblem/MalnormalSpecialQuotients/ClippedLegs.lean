import WellNestedWordProblem.MalnormalSpecialQuotients.ClippedCollarChains

/-! Interval parameters for a concatenation of geodesic pieces.
Clipping two adjacent pieces preserves their cancellation bound. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore

variable {V : Type} {D : Distance V}

def clipIndex (lo hi i : ℕ) : ℕ := min hi (max lo i)

theorem monotone_clipIndex (lo hi : ℕ) : Monotone (clipIndex lo hi) :=
  fun _ _ h => min_le_min_left _ (max_le_max_left _ h)

theorem clipIndex_inside {lo hi i : ℕ} (first : lo ≤ i) (last : i ≤ hi) : clipIndex lo hi i = i := by
  simp [clipIndex, max_eq_right first, min_eq_right last]

theorem clipIndex_before {lo hi i : ℕ} (nonempty : lo ≤ hi) (before : i ≤ lo) :
    clipIndex lo hi i = lo := by
  simp [clipIndex, max_eq_left before, min_eq_right nonempty]

theorem clipIndex_after {lo hi i : ℕ} (after : hi ≤ i) : clipIndex lo hi i = hi := by
  exact min_eq_left (after.trans (le_max_right ..))

theorem index_between_breakpoints (b : ℕ→ℕ) (x n : ℕ) (first : b 0 ≤ x) (last : x ≤ b (n+1)) :
    ∃ i ≤ n, b i ≤ x ∧ x ≤ b (i+1) := by
  induction n with
  | zero => exact ⟨0, le_rfl, first, last⟩
  | succ n ih =>
    by_cases h : x ≤ b (n+1)
    · obtain ⟨i, hi, start, stop⟩ := ih h
      exact ⟨i, hi.trans (by omega), start, stop⟩
    · exact ⟨n+1, le_rfl, by omega, last⟩

theorem index_strictly_before_breakpoint (b : ℕ→ℕ) (x n : ℕ) (first : b 0 ≤ x) (last : x < b (n+1)) :
    ∃ i ≤ n, b i ≤ x ∧ x < b (i+1) := by
  induction n with
  | zero => exact ⟨0, le_rfl, first, last⟩
  | succ n ih =>
    by_cases h : x < b (n+1)
    · obtain ⟨i, hi, start, stop⟩ := ih h
      exact ⟨i, hi.trans (by omega), start, stop⟩
    · exact ⟨n+1, le_rfl, by omega, last⟩

theorem clipped_leg_distance (v : ℕ→V) {a b lo hi : ℕ} (ordered : a ≤ b) (clip : lo ≤ hi)
    (straight : ∀ x y, a ≤ x → x ≤ y → y ≤ b → D.d (v x) (v y) = y-x) :
    D.d (v (clipIndex lo hi a)) (v (clipIndex lo hi b))=
      clipIndex lo hi b-clipIndex lo hi a := by
  by_cases before : b ≤ lo
  · rw [clipIndex_before clip (ordered.trans before), clipIndex_before clip before, D.refl, Nat.sub_self]
  by_cases after : hi ≤ a
  · rw [clipIndex_after after, clipIndex_after (after.trans ordered), D.refl, Nat.sub_self]
  apply straight
  · exact le_min (by omega) (le_max_right ..)
  · exact monotone_clipIndex lo hi ordered
  · exact (min_le_right ..).trans (max_le (by omega) le_rfl)

theorem clipped_corner_excess (v : ℕ→V) {a b c lo hi K : ℕ}
    (ab : a ≤ b) (bc : b ≤ c) (clip : lo ≤ hi)
    (left : ∀ x y, a ≤ x → x ≤ y → y ≤ b → D.d (v x) (v y) = y-x)
    (right : ∀ x y, b ≤ x → x ≤ y → y ≤ c → D.d (v x) (v y) = y-x)
    (excess : D.d (v a) (v b)+D.d (v b) (v c) ≤ D.d (v a) (v c)+K) :
    D.d (v (clipIndex lo hi a)) (v (clipIndex lo hi b))+
      D.d (v (clipIndex lo hi b)) (v (clipIndex lo hi c))≤
      D.d (v (clipIndex lo hi a)) (v (clipIndex lo hi c))+K := by
  by_cases before : b ≤ lo
  · rw [clipIndex_before clip (ab.trans before), clipIndex_before clip before, D.refl, zero_add]
    omega
  by_cases after : hi ≤ b
  · rw [clipIndex_after after, clipIndex_after (after.trans bc), D.refl, add_zero]
    omega
  rw [clipIndex_inside (show lo ≤ b by omega) (show b ≤ hi by omega)]
  have aa : a ≤ clipIndex lo hi a := le_min (by omega) (le_max_right ..)
  have ba : clipIndex lo hi a ≤ b := (min_le_right ..).trans (max_le (by omega) ab)
  have cb : b ≤ clipIndex lo hi c := le_min (by omega) (bc.trans (le_max_right ..))
  have cc : clipIndex lo hi c ≤ c := (min_le_right ..).trans (max_le (by omega) le_rfl)
  apply corner_bound_of_truncation _ _ excess
  · rw [left _ _ le_rfl aa ba, left _ _ aa ba le_rfl, left a b le_rfl ab le_rfl]
    omega
  · rw [right _ _ le_rfl cb cc, right _ _ cb cc le_rfl, right b c le_rfl bc le_rfl]
    omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.clipped_corner_excess
