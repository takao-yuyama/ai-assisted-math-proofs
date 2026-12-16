import WNAlternatingOpenStrips

/-! Only consecutive clipped pieces of an alternating boundary can meet. -/

namespace WellNestedWordProblem.GraphEnds

open Set

variable {X : Type} [TopologicalSpace X] (S : ℤ → Set X)

/-- Pieces whose indices differ by at least two are disjoint, even if
the corresponding uncut boundaries intersect. -/
theorem clippedShoreBoundary_disjoint_of_index_gap
    (nested : ∀ i, closure (S (i + 2)) ⊆ S i)
    (last : ∀ x : X, ∃ e o : ℤ,
      (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    {i j : ℤ} (gap : i + 2 ≤ j) :
    Disjoint (clippedShoreBoundary S i) (clippedShoreBoundary S j) := by
  apply Set.disjoint_left.mpr
  intro x atI atJ
  obtain ⟨e, o, even, odd⟩ := last x
  have earlier_of_same_parity {u w : ℤ} (earlier : u ≤ w) (parity : u % 2 = w % 2)
      (atW : x ∈ S w) : x ∈ S u := by
    have index : u / 2 ≤ w / 2 := by omega
    by_cases isEven : w % 2 = 0
    · have hu : u = 2 * (u / 2) := by omega
      have hw : w = 2 * (w / 2) := by omega
      exact hu ▸ (even _).mpr (index.trans ((even _).mp (hw ▸ atW)))
    · have hu : u = 2 * (u / 2) + 1 := by omega
      have hw : w = 2 * (w / 2) + 1 := by omega
      exact hu ▸ (odd _).mpr (index.trans ((odd _).mp (hw ▸ atW)))
  have beforeJ : x ∈ S (j - 2) := nested (j - 2) (by
    rw [sub_add_cancel]
    exact atJ.1.1)
  by_cases parity : i % 2 = (j - 2) % 2
  · exact atI.1.2 (earlier_of_same_parity (by omega) parity beforeJ)
  · exact atI.2.2 (earlier_of_same_parity (by omega) (by omega) beforeJ)

/-- All clipped pieces through one point have indices in a pair of
consecutive integers. -/
theorem index_separation_of_mem_clippedShoreBoundaries
    (nested : ∀ i, closure (S (i + 2)) ⊆ S i)
    (last : ∀ x : X, ∃ e o : ℤ,
      (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    {x : X} {i j : ℤ} (atI : x ∈ clippedShoreBoundary S i) (atJ : x ∈ clippedShoreBoundary S j) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  constructor
  · by_contra! gap
    exact Set.disjoint_left.mp (clippedShoreBoundary_disjoint_of_index_gap S nested last
      (i := j) (j := i) (by omega)) atJ atI
  · by_contra! gap
    exact Set.disjoint_left.mp (clippedShoreBoundary_disjoint_of_index_gap S nested last
      (i := i) (j := j) (by omega)) atI atJ

end WellNestedWordProblem.GraphEnds
