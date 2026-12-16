import WNFiniteFacePaths

/-! Give the clipped face segments their endpoint graph. The neighbour
of a vertex on a given segment is its other endpoint. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {I X : Type*}

/-- The vertices of the segment graph are the given vertices and its
edges are the segments with the specified pairs of endpoints. -/
def faceSegmentGraph (start finish : I → X) (nondegenerate : ∀ i, start i ≠ finish i) : SimpleGraph X where
  Adj v w := ∃ i, (start i = v ∧ finish i = w) ∨ (finish i = v ∧ start i = w)
  symm := by
    refine ⟨?_⟩
    rintro _ _ ⟨i, h | h⟩
    · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    refine ⟨?_⟩
    rintro v ⟨i, h | h⟩
    · exact nondegenerate i (h.1.trans h.2.symm)
    · exact nondegenerate i (h.2.trans h.1.symm)

noncomputable section

variable (start finish : I → X) (nondegenerate : ∀ i, start i ≠ finish i)

local notation "D" => faceSegmentGraph start finish nondegenerate

/-- If two distinct pieces cannot have the same pair of endpoints,
incident pieces correspond bijectively to neighboring vertices. -/
def faceSegmentGraphNeighborEquiv (v : X)
    (unique : ∀ {i j}, (start i = start j ∧ finish i = finish j) ∨
      (start i = finish j ∧ finish i = start j) → i = j) :
    {i : I | start i = v ∨ finish i = v} ≃ (D).neighborSet v := by
  classical
  let step (i : {i : I | start i = v ∨ finish i = v}) : (D).neighborSet v :=
    ⟨if start i.val = v then finish i.val else start i.val, by
      by_cases atStart : start i.val = v
      · exact ⟨i.val, Or.inl ⟨atStart, (ite_eq_left atStart).symm⟩⟩
      · exact ⟨i.val, Or.inr ⟨i.property.resolve_left atStart, (ite_eq_right atStart).symm⟩⟩⟩
  refine Equiv.ofBijective step ⟨?_, ?_⟩
  · intro i j eq
    apply Subtype.ext
    apply unique
    have same := congrArg Subtype.val eq
    change (if start i.val = v then finish i.val else start i.val) =
      (if start j.val = v then finish j.val else start j.val) at same
    by_cases left : start i.val = v
    · by_cases right : start j.val = v
      · exact Or.inl ⟨left.trans right.symm, by simpa [left, right] using same⟩
      · exact Or.inr ⟨left.trans (j.property.resolve_left right).symm, by simpa [left, right] using same⟩
    · by_cases right : start j.val = v
      · exact Or.inr ⟨by simpa [left, right] using same, (i.property.resolve_left left).trans right.symm⟩
      · exact Or.inl ⟨by simpa [left, right] using same,
           (i.property.resolve_left left).trans (j.property.resolve_left right).symm⟩
  · rintro ⟨w, i, h | h⟩
    · exact ⟨⟨i, Or.inl h.1⟩, Subtype.ext ((ite_eq_left h.1).trans h.2)⟩
    · have atFinish : start i ≠ v := fun eq => nondegenerate i (eq.trans h.1.symm)
      exact ⟨⟨i, Or.inr h.1⟩, Subtype.ext ((ite_eq_right atFinish).trans h.2)⟩

theorem degree_faceSegmentGraph [Fintype X] [DecidableRel (D).Adj] (v : X)
    (unique : ∀ {i j}, (start i = start j ∧ finish i = finish j) ∨
      (start i = finish j ∧ finish i = start j) → i = j) :
    (D).degree v = Nat.card {i : I | start i = v ∨ finish i = v} := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (faceSegmentGraphNeighborEquiv start finish nondegenerate v unique).symm

/-- A finite family of face segments with the stated incident counts
yields a path between the two possible terminals. Each edge on the
path is an original piece of the family. -/
theorem exists_isPath_of_faceSegment_incidence [Fintype X] [DecidableRel (D).Adj] {u v : X}
    (unique : ∀ {i j}, (start i = start j ∧ finish i = finish j) ∨
      (start i = finish j ∧ finish i = start j) → i = j)
    (first : Nat.card {i : I | start i = u ∨ finish i = u} = 1)
    (remaining : ∀ x, x ≠ u → x ≠ v → Even (Nat.card {i : I | start i = x ∨ finish i = x})) :
    ∃ p : (D).Walk u v, p.IsPath := by
  apply exists_isPath_of_only_two_odd_degrees
  · rw [degree_faceSegmentGraph start finish nondegenerate u unique, first]
    decide
  · intro x odd
    by_contra! elsewhere
    rw [degree_faceSegmentGraph start finish nondegenerate x unique] at odd
    obtain ⟨k, hk⟩ := remaining x elsewhere.1 elsewhere.2
    obtain ⟨l, hl⟩ := odd
    omega

private theorem sum_walk_darts_le_sum_covering_faceSegments {M : Type*} [PseudoMetricSpace M]
    (pos : X → M) {u v : X} (walk : (D).Walk u v) (trail : walk.IsTrail) (pieces : Finset I)
    (covers : ∀ e ∈ walk.edges, ∃ j ∈ pieces, Sym2.mk (start j) (finish j) = e) :
    (walk.darts.map (fun d => dist (pos d.fst) (pos d.snd))).sum ≤
      ∑ j ∈ pieces, dist (pos (start j)) (pos (finish j)) := by
  classical
  let weight : Sym2 X → ℝ := Sym2.lift ⟨fun x y => dist (pos x) (pos y), fun x y => dist_comm _ _⟩
  let edge (j : I) : Sym2 X := Sym2.mk (start j) (finish j)
  have contained : walk.edges.toFinset ⊆ pieces.image edge := by
    intro e he
    exact Finset.mem_image.mpr (covers e (List.mem_toFinset.mp he))
  have nonnegative (e : Sym2 X) : 0 ≤ weight e := by
    induction e using Sym2.inductionOn with
    | hf x y => exact dist_nonneg
  calc
    _ = (walk.edges.map weight).sum := by
      rw [Walk.edges_eq_map_darts, List.map_map]
      rfl
    _ = ∑ e ∈ walk.edges.toFinset, weight e := (List.sum_toFinset weight trail.edges_nodup).symm
    _ ≤ ∑ e ∈ pieces.image edge, weight e :=
      Finset.sum_le_sum_of_subset_of_nonneg contained fun e _ _ => nonnegative e
    _ ≤ ∑ j ∈ pieces, dist (pos (start j)) (pos (finish j)) :=
      Finset.sum_image_le_of_nonneg (s := pieces) (g := edge) fun e _ => nonnegative e

private theorem exists_segment_of_mem_edges {u v : X}
    (walk : (D).Walk u v) {e : Sym2 X} (mem : e ∈ walk.edges) :
    ∃ j, Sym2.mk (start j) (finish j) = e := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp (walk.edges_eq_map_darts ▸ mem)
  obtain ⟨j, eq | eq⟩ := d.adj
  · exact ⟨j, Sym2.eq_iff.mpr (Or.inl eq)⟩
  · exact ⟨j, Sym2.eq_iff.mpr (Or.inr ⟨eq.2, eq.1⟩)⟩

/-- An edge-simple walk uses at most the total length of the given segments. -/
theorem sum_walk_darts_le_sum_faceSegments [Fintype I] {M : Type*} [PseudoMetricSpace M]
    (pos : X → M) {u v : X} (walk : (D).Walk u v) (trail : walk.IsTrail) :
    (walk.darts.map (fun d => dist (pos d.fst) (pos d.snd))).sum ≤
      ∑ j : I, dist (pos (start j)) (pos (finish j)) := by
  apply sum_walk_darts_le_sum_covering_faceSegments start finish nondegenerate pos walk trail Finset.univ
  intro e mem
  obtain ⟨j, eq⟩ := exists_segment_of_mem_edges start finish nondegenerate walk mem
  exact ⟨j, Finset.mem_univ j, eq⟩

/-- An omitted segment can be charged in full against the length bound. -/
theorem dist_add_omitted_length_le_sum_faceSegments [Fintype I] {M : Type*} [PseudoMetricSpace M]
    (pos : X → M) {u v : X} (walk : (D).Walk u v) (trail : walk.IsTrail) {j : I}
    (omitted : Sym2.mk (start j) (finish j) ∉ walk.edges) :
    dist (pos u) (pos v) + dist (pos (start j)) (pos (finish j)) ≤ ∑ k : I, dist (pos (start k)) (pos (finish k)) := by
  classical
  have covers (e : Sym2 X) (mem : e ∈ walk.edges) :
      ∃ k ∈ Finset.univ.erase j, Sym2.mk (start k) (finish k) = e := by
    obtain ⟨k, eq⟩ := exists_segment_of_mem_edges start finish nondegenerate walk mem
    have ne : k ≠ j := fun same => omitted (by simpa only [← eq, same] using mem)
    exact ⟨k, Finset.mem_erase.mpr ⟨ne, Finset.mem_univ k⟩, eq⟩
  have reduced := sum_walk_darts_le_sum_covering_faceSegments start finish nondegenerate pos walk trail
    (Finset.univ.erase j) covers
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact add_le_add ((dist_le_sum_walk_darts pos walk).trans reduced) le_rfl

/-- If a given positive-length segment is absent from the walk, the
distance between the endpoints is strictly below the full sum. -/
theorem dist_lt_sum_faceSegments_of_notMem_edges [Fintype I] {M : Type*} [PseudoMetricSpace M]
    (pos : X → M) {u v : X} (walk : (D).Walk u v) (trail : walk.IsTrail) {j : I}
    (omitted : Sym2.mk (start j) (finish j) ∉ walk.edges)
    (positive : 0 < dist (pos (start j)) (pos (finish j))) :
    dist (pos u) (pos v) < ∑ k : I, dist (pos (start k)) (pos (finish k)) :=
  (lt_add_of_pos_right _ positive).trans_le
    (dist_add_omitted_length_le_sum_faceSegments start finish nondegenerate pos walk trail omitted)

end

end WellNestedWordProblem.GraphEnds
