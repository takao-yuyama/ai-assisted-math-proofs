import WNAlternatingOpenStripAdjacency
import Mathlib.Topology.UnitInterval

/-! A clipped segment can end at an interior parameter only on the
boundary of an adjacent shore. -/

namespace WellNestedWordProblem.GraphEnds

open Set

variable {X : Type} [TopologicalSpace X] (S : ℤ → Set X)

private theorem mem_open_strip_of_avoid_adjacent_boundaries {n : ℤ} {x : X}
    (hx : x ∈ clippedShoreBoundary S n)
    (previous : x ∉ closure (S (n - 1)) \ S (n - 1))
    (next : x ∉ closure (S (n + 1)) \ S (n + 1)) :
    x ∈ S (n - 1) \ closure (S (n + 1)) := by
  exact ⟨not_not.mp (fun off => previous ⟨hx.2.1, off⟩), fun on => next ⟨on, hx.2.2⟩⟩

/-- An endpoint of the clipped parameter interval in the interior of an
original arc belongs to one of the adjoining shore boundaries. -/
theorem clippedShoreBoundary_parameter_endpoints
    (hopen : ∀ n, IsOpen (S n))
    {arc : unitInterval → X} (continuousArc : Continuous arc) {n : ℤ}
    (onBoundary : ∀ t, arc t ∈ closure (S n) \ S n)
    {lo hi : unitInterval} (ordered : lo ≤ hi)
    (clipped : arc ⁻¹' clippedShoreBoundary S n = Icc lo hi) :
    (lo = 0 ∨ arc lo ∈ (closure (S (n - 1)) \ S (n - 1)) ∪
      (closure (S (n + 1)) \ S (n + 1))) ∧
    (hi = 1 ∨ arc hi ∈ (closure (S (n - 1)) \ S (n - 1)) ∪
      (closure (S (n + 1)) \ S (n + 1))) := by
  let U := arc ⁻¹' (S (n - 1) \ closure (S (n + 1)))
  have openU : IsOpen U := ((hopen (n - 1)).sdiff isClosed_closure).preimage continuousArc
  have subset : U ⊆ Icc lo hi := by
    intro t ht
    rw [← clipped]
    exact ⟨onBoundary t, subset_closure ht.1, fun h => ht.2 (subset_closure h)⟩
  have near (t : unitInterval) (ht : t ∈ Icc lo hi)
      (noNeighbor : arc t ∉ (closure (S (n - 1)) \ S (n - 1)) ∪
        (closure (S (n + 1)) \ S (n + 1))) : t ∈ U := by
    have here : t ∈ arc ⁻¹' clippedShoreBoundary S n := by rw [clipped]; exact ht
    exact mem_open_strip_of_avoid_adjacent_boundaries S here
      (fun h => noNeighbor (Or.inl h)) (fun h => noNeighbor (Or.inr h))
  constructor
  · rw [or_iff_not_imp_left]
    intro off
    by_contra noNeighbor
    have nonempty : (Iio lo).Nonempty := ⟨0, lt_of_le_of_ne lo.property.1
      (fun h => off (Subtype.ext h.symm))⟩
    have limit : lo ∈ closure (Iio lo) := closure_Iio' nonempty ▸ self_mem_Iic
    obtain ⟨t, ht, before⟩ := mem_closure_iff.mp limit U openU (near lo ⟨le_rfl, ordered⟩ noNeighbor)
    exact not_lt_of_ge (subset ht).1 before
  · rw [or_iff_not_imp_left]
    intro off
    by_contra noNeighbor
    have nonempty : (Ioi hi).Nonempty := ⟨1, lt_of_le_of_ne hi.property.2
      (fun h => off (Subtype.ext h))⟩
    have limit : hi ∈ closure (Ioi hi) := closure_Ioi' nonempty ▸ self_mem_Ici
    obtain ⟨t, ht, after⟩ := mem_closure_iff.mp limit U openU (near hi ⟨ordered, le_rfl⟩ noNeighbor)
    exact not_lt_of_ge (subset ht).2 after

/-- An adjacent boundary contact belongs to the adjacent clipped
piece as well. Among other clipped pieces this neighbor is unique. -/
theorem clippedShoreBoundary_existsUnique_neighbor
    (nested : ∀ n, closure (S (n + 2)) ⊆ S n)
    (last : ∀ x : X, ∃ e o : ℤ,
      (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    {x : X} {n : ℤ} (own : x ∈ clippedShoreBoundary S n)
    (contact : x ∈ (closure (S (n - 1)) \ S (n - 1)) ∪
      (closure (S (n + 1)) \ S (n + 1))) :
    ∃! j : ℤ, j ≠ n ∧ x ∈ clippedShoreBoundary S j := by
  obtain before | after := contact
  · have ownBoundary : x ∈ closure (S ((n - 1) + 1)) \ S ((n - 1) + 1) := by
      simpa only [sub_add_cancel] using own.1
    have previous := (mem_consecutive_clipped_boundaries S nested (n - 1) before ownBoundary).1
    refine ⟨n - 1, ⟨by omega, previous⟩, ?_⟩
    rintro j ⟨ne, candidate⟩
    have nearOwn := index_separation_of_mem_clippedShoreBoundaries S nested last own candidate
    have nearPrevious := index_separation_of_mem_clippedShoreBoundaries S nested last previous candidate
    omega
  · have next := (mem_consecutive_clipped_boundaries S nested n own.1 after).2
    refine ⟨n + 1, ⟨by omega, next⟩, ?_⟩
    rintro j ⟨ne, candidate⟩
    have nearOwn := index_separation_of_mem_clippedShoreBoundaries S nested last own candidate
    have nearNext := index_separation_of_mem_clippedShoreBoundaries S nested last next candidate
    omega

end WellNestedWordProblem.GraphEnds
