import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! For the segment graph in a face, two odd-degree vertices are
joined by an edge-simple path. The metric comparison uses its darts. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X : Type*} {G : SimpleGraph X}

/-- In a finite segment graph, the only two odd-degree vertices lie
in the same component. -/
theorem exists_isPath_of_only_two_odd_degrees [Fintype X] [DecidableRel G.Adj]
    {u v : X} (start : Odd (G.degree u))
    (others : ∀ x, Odd (G.degree x) → x = u ∨ x = v) :
    ∃ p : G.Walk u v, p.IsPath := by
  classical
  let R := {x | G.Reachable u x}
  let first : R := ⟨u, Reachable.rfl⟩
  have degree (x : R) : (G.induce R).degree x = G.degree x :=
    degree_induce_of_neighborSet_subset (s := R) (v := x)
      (fun _ edge => x.property.trans edge.reachable)
  have oddFirst : Odd ((G.induce R).degree first) := by
    rw [degree]
    exact start
  obtain ⟨last, different, oddLast⟩ := (G.induce R).exists_ne_odd_degree_of_exists_odd_degree first oddFirst
  rw [degree] at oddLast
  rcases others last.val oddLast with eq | eq
  · exact (different (Subtype.ext eq)).elim
  · exact (eq ▸ last.property : G.Reachable u v).exists_isPath

variable {M : Type*} [PseudoMetricSpace M]

/-- The direct distance between the endpoints is bounded by the sum
of the embedded lengths of the darts of the walk. -/
theorem dist_le_sum_walk_darts (pos : X → M) {u v : X} (walk : G.Walk u v) :
    dist (pos u) (pos v) ≤ (walk.darts.map (fun d => dist (pos d.fst) (pos d.snd))).sum := by
  induction walk with
  | nil => simp
  | @cons u w v adj rest ih =>
    simpa only [Walk.darts_cons, List.map_cons, List.sum_cons] using
      (dist_triangle (pos u) (pos w) (pos v)).trans (add_le_add le_rfl ih)

/-- Shortening a walk at a corner saves its full triangle defect. -/
theorem dist_add_triangle_defect_le_sum_walk_darts_of_corner (pos : X → M) {u x y z v : X}
    (before : G.Walk u x) (left : G.Adj x y) (right : G.Adj y z) (after : G.Walk z v) :
    dist (pos u) (pos v) + (dist (pos x) (pos y) + dist (pos y) (pos z) - dist (pos x) (pos z)) ≤
      ((before.append (.cons left (.cons right after))).darts.map
        (fun d => dist (pos d.fst) (pos d.snd))).sum := by
  have first := dist_le_sum_walk_darts pos before
  have last := dist_le_sum_walk_darts pos after
  have across := dist_triangle (pos u) (pos x) (pos v)
  have remainder := dist_triangle (pos x) (pos z) (pos v)
  simp only [Walk.darts_append, Walk.darts_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

/-- A simple path containing two edges at the corner saves the same
defect regardless of the orientation in which it traverses them. -/
theorem dist_add_triangle_defect_le_sum_walk_darts_of_corner_edges (pos : X → M) {u x y z v : X}
    (path : G.Walk u v) (simple : path.IsPath) (distinct : x ≠ z)
    (left : Sym2.mk x y ∈ path.edges) (right : Sym2.mk y z ∈ path.edges) :
    dist (pos u) (pos v) + (dist (pos x) (pos y) + dist (pos y) (pos z) - dist (pos x) (pos z)) ≤ (path.darts.map (fun d => dist (pos d.fst) (pos d.snd))).sum := by
  classical
  let before := path.takeUntil y (path.snd_mem_support_of_mem_edges left)
  let after := path.dropUntil y (path.snd_mem_support_of_mem_edges left)
  have split : before.append after = path := path.take_spec _
  have simpleBefore : before.IsPath := (split.symm ▸ simple : (before.append after).IsPath).of_append_left
  have simpleAfter : after.IsPath := (split.symm ▸ simple : (before.append after).IsPath).of_append_right
  have leftSide : Sym2.mk y x ∈ before.edges ∨ Sym2.mk y x ∈ after.edges := by
    rw [← split, Walk.edges_append, List.mem_append] at left
    simpa only [show Sym2.mk x y = Sym2.mk y x from Sym2.eq_swap] using left
  have rightSide : Sym2.mk y z ∈ before.edges ∨ Sym2.mk y z ∈ after.edges := by
    rwa [← split, Walk.edges_append, List.mem_append] at right
  have across {e f : X} (inBefore : Sym2.mk y e ∈ before.edges) (inAfter : Sym2.mk y f ∈ after.edges)
      : dist (pos u) (pos v) + (dist (pos e) (pos y) + dist (pos y) (pos f) - dist (pos e) (pos f)) ≤
          (path.darts.map (fun d => dist (pos d.fst) (pos d.snd))).sum := by
    have penultimate := simpleBefore.eq_penultimate_of_mem_edges inBefore
    have first := simpleAfter.eq_snd_of_mem_edges inAfter
    have notNilBefore : ¬ before.Nil := Walk.edges_eq_nil.not.mp (List.ne_nil_of_mem inBefore)
    have notNilAfter : ¬ after.Nil := Walk.edges_eq_nil.not.mp (List.ne_nil_of_mem inAfter)
    have l := before.adj_penultimate notNilBefore
    have r := after.adj_snd notNilAfter
    have parts : before.dropLast.append (.cons l (.cons r after.tail)) = path := calc
      _ = before.dropLast.append (l.toWalk.append (.cons r after.tail)) := rfl
      _ = (before.dropLast.concat l).append (.cons r after.tail) := by
        rw [Walk.concat_eq_append, Walk.append_assoc]
      _ = before.append after := by rw [Walk.concat_dropLast, Walk.cons_tail_eq after notNilAfter]
      _ = path := split
    simpa only [parts, ← penultimate, ← first] using
      dist_add_triangle_defect_le_sum_walk_darts_of_corner pos before.dropLast l r after.tail
  rcases leftSide with leftBefore | leftAfter <;> rcases rightSide with rightBefore | rightAfter
  · exact (distinct ((simpleBefore.eq_penultimate_of_mem_edges leftBefore).trans
      (simpleBefore.eq_penultimate_of_mem_edges rightBefore).symm)).elim
  · exact across leftBefore rightAfter
  · simpa only [dist_comm (pos z) (pos x), dist_comm (pos z) (pos y), dist_comm (pos y) (pos x),
      add_comm (dist (pos y) (pos z)) (dist (pos x) (pos y))] using across rightBefore leftAfter
  · exact (distinct ((simpleAfter.eq_snd_of_mem_edges leftAfter).trans
      (simpleAfter.eq_snd_of_mem_edges rightAfter).symm)).elim

/-- If a corner of the walk admits a strict two-segment comparison,
its full length strictly exceeds the distance between its endpoints. -/
theorem dist_lt_sum_walk_darts_of_corner (pos : X → M) {u x y z v : X}
    (before : G.Walk u x) (left : G.Adj x y) (right : G.Adj y z) (after : G.Walk z v)
    (strict : dist (pos x) (pos z) < dist (pos x) (pos y) + dist (pos y) (pos z)) :
    dist (pos u) (pos v) <
      ((before.append (.cons left (.cons right after))).darts.map
        (fun d => dist (pos d.fst) (pos d.snd))).sum :=
  (lt_add_of_pos_right _ (sub_pos.mpr strict)).trans_le
    (dist_add_triangle_defect_le_sum_walk_darts_of_corner pos before left right after)

/-- If a simple path uses both segments at a strict corner, it uses
them consecutively in one of the two orientations. Its chord is
strictly shorter than the sum of its dart lengths. -/
theorem dist_lt_sum_walk_darts_of_corner_edges (pos : X → M) {u x y z v : X}
    (path : G.Walk u v) (simple : path.IsPath) (distinct : x ≠ z)
    (left : Sym2.mk x y ∈ path.edges) (right : Sym2.mk y z ∈ path.edges)
    (strict : dist (pos x) (pos z) < dist (pos x) (pos y) + dist (pos y) (pos z)) :
    dist (pos u) (pos v) < (path.darts.map (fun d => dist (pos d.fst) (pos d.snd))).sum :=
  (lt_add_of_pos_right _ (sub_pos.mpr strict)).trans_le
    (dist_add_triangle_defect_le_sum_walk_darts_of_corner_edges pos path simple distinct left right)

end WellNestedWordProblem.GraphEnds
