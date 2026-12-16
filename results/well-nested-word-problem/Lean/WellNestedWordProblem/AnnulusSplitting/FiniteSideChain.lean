import Mathlib.Topology.Connected.Clopen

/-! A finite chain of overlapping closed sides cannot close up around a
point omitted by all its sides. The first putative nonadjacent crossing
would put every boundary point of the union in one of its interiors. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open Set

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]

/-- At a first nonadjacent crossing, the two end walls would meet, with
each placing a boundary point inside the far side. This is impossible if
the intervening sides have the specified neighbor incidences and there
is a point outside the whole union. -/
theorem not_crossing_of_finite_side_chain
    (L R : ℕ → Set X) (p q : ℕ → X)
    (closedL : ∀ i, IsClosed (L i)) (closedR : ∀ i, IsClosed (R i))
    (cover : ∀ i, L i ∪ R i = univ) (poles : ∀ i, L i ∩ R i = {p i, q i})
    (apart : ∀ i j, i ≠ j → Disjoint ({p i, q i} : Set X) {p j, q j})
    (next : ∀ i, p i ∈ L (i + 1)) (previous : ∀ i, q (i + 1) ∈ L i)
    (k : ℕ) (far : 2 < k) {x : X} (outside : ∀ i, i ≤ k → x ∉ L i)
    (awayFirst : Disjoint (L 0) (L (k - 1))) (awayLast : Disjoint (L 1) (L k))
    (atFirst : (({p 0, q 0} : Set X) ∩ L k).Nonempty)
    (atLast : (({p k, q k} : Set X) ∩ L 0).Nonempty) : False := by
  classical
  have first : q 0 ∈ L k := by
    obtain ⟨z, hz, inside⟩ := atFirst
    rcases hz with same | same
    · change z = p 0 at same
      subst z
      exact (Set.disjoint_left.mp awayLast (next 0) inside).elim
    · rwa [mem_singleton_iff.mp same] at inside
  have last : p k ∈ L 0 := by
    obtain ⟨z, hz, inside⟩ := atLast
    rcases hz with same | same
    · change z = p k at same
      rwa [same] at inside
    · have prev := previous (k - 1)
      rw [show k - 1 + 1 = k by omega] at prev
      exact (Set.disjoint_left.mp awayFirst inside ((mem_singleton_iff.mp same).symm ▸ prev)).elim
  have coversPole (i : ℕ) (hi : i ≤ k) {z : X} (hz : z ∈ ({p i, q i} : Set X)) :
      ∃ j ≤ k, j ≠ i ∧ z ∈ L j := by
    rcases hz with h | h
    · change z = p i at h
      subst z
      by_cases ends : i = k
      · subst i
        exact ⟨0, by omega, by omega, last⟩
      · exact ⟨i + 1, by omega, by omega, next i⟩
    · have hq := mem_singleton_iff.mp h
      subst z
      by_cases start : i = 0
      · subst i
        exact ⟨k, le_rfl, by omega, first⟩
      · have prev := previous (i - 1)
        rw [show i - 1 + 1 = i by omega] at prev
        exact ⟨i - 1, by omega, by omega, prev⟩
  let U := ⋃ i ∈ (Finset.range (k + 1) : Set ℕ), L i
  have closedU : IsClosed U := isClosed_biUnion_finset fun i _ => closedL i
  have interiorL (i : ℕ) {z : X} (away : z ∉ R i) : z ∈ interior (L i) := by
    refine interior_maximal (t := (R i)ᶜ) ?_ (closedR i).isOpen_compl away
    intro y hy
    exact (show y ∈ L i ∪ R i from (cover i).symm ▸ mem_univ y).resolve_right hy
  have openU : IsOpen U := by
    apply subset_interior_iff_isOpen.mp
    intro z hz
    obtain ⟨i, hi, here⟩ := mem_iUnion₂.mp hz
    have into (j : ℕ) (hj : j ≤ k) : L j ⊆ U :=
      fun _ on => mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), on⟩
    have iLe : i ≤ k := by
      have lt := Finset.mem_range.mp hi
      omega
    by_cases h : z ∈ R i
    · have atPole : z ∈ ({p i, q i} : Set X) :=
        poles i ▸ (show z ∈ L i ∩ R i from ⟨here, h⟩)
      obtain ⟨j, hj, ne, on⟩ := coversPole i iLe atPole
      have away : z ∉ R j := fun both => Set.disjoint_left.mp (apart i j ne.symm) atPole
        (poles j ▸ (show z ∈ L j ∩ R j from ⟨on, both⟩))
      exact interior_mono (into j hj) (interiorL j away)
    · exact interior_mono (into i iLe) (interiorL i h)
  have nonempty : U.Nonempty := ⟨q 0, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), first⟩⟩
  have all := IsClopen.eq_univ ⟨closedU, openU⟩ nonempty
  obtain ⟨i, hi, inside⟩ := mem_iUnion₂.mp (show x ∈ U from all.symm ▸ mem_univ x)
  have lt := Finset.mem_range.mp hi
  exact outside i (by omega) inside

end WellNestedWordProblem.Geometry.RayBoundary

#print axioms WellNestedWordProblem.Geometry.RayBoundary.not_crossing_of_finite_side_chain
