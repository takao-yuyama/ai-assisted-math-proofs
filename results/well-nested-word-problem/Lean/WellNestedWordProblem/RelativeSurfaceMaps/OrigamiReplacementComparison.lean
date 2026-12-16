import WellNestedWordProblem.RelativeSurfaceMaps.LiftedFoldLoopMaps
import WellNestedWordProblem.RelativeSurfaceMaps.BlockMaximum
import WellNestedWordProblem.RelativeSurfaceMaps.MaximumUnfolding

/-! A proposed replacement, with its locally irreducible source, is
compared with the actual maximum over essential origamis. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} [Fintype I] {w : Multiword I E} (M : Competitor w)

/-- The folded graph of the origami competitor. -/
def middle : PeripheralGraph w :=
  M.origami.quotient (M.origami.global_of_local M.essential.local_consistency) M.separated

theorem middle_folded : Folded M.middle.src M.middle.dst M.middle.label :=
  M.folded

theorem middle_degree (t : Tag w) : Nat.card {v : M.middle.V // t ∈ M.middle.used v} = M.degree :=
  (M.origami.quotient_phase_count _ _ t).trans (M.uniform t)

theorem middle_defect : M.middle.eulerDefect = M.graph.eulerDefect :=
  M.origami.quotient_eulerDefect M.essential M.separated

theorem middle_edgesRead : M.middle.EdgesRead :=
  M.origami.quotient_edgesRead _ _ M.edgesRead

theorem middle_visited (v : M.middle.V) : ∃ s, M.middle.vertex s = v := by
  let P := M.origami.projection (M.origami.global_of_local M.essential.local_consistency) M.separated
  exact P.image_vertices_visited M.origami.vertexComponent_surjective M.visited v

/-- Unfold the actual folded quotient while retaining all visits,
edge coverage, and Euler defect. -/
theorem unfold_middle :
    ∃ U : PeripheralGraph w, ∃ P : U.Projection M.middle,
      Unfolding P ∧ U.EdgesRead ∧ (∀ u, ∃ s, U.vertex s = u) ∧
      (∀ u, (U.localPiece u).DeletionConnected) ∧ U.eulerDefect = M.graph.eulerDefect ∧
      ∀ t : Tag w, Nat.card {v : U.V // t ∈ U.used v} = M.degree := by
  obtain ⟨U,P,chain,read,deletion,count,defect⟩ := M.middle.unfold_with_phase_counts M.middle_edgesRead
  exact ⟨U,P,chain,read,chain.vertices_visited M.middle_visited read,deletion,
    defect.trans M.middle_defect,fun t => (count t).trans (M.middle_degree t)⟩

variable {U W S : PeripheralGraph w} {P : U.Projection M.middle}
variable (chain : Unfolding P) {d : ℕ} {C : VisitCover W U d} (D : C.Immersion)

include chain D in
/-- Factor the physical replacement into the original folded quotient
and use its projected locally irreducible source to realize a competitor.
The resulting boundary degree is the old degree times the replacement degree. -/
theorem realize_replacement (source : S.Projection W)
    (injective : ∀ u, Function.Injective (source.loopMap u))
    (read : S.EdgesRead) (visited : ∀ u, ∃ s, S.vertex s = u)
    (links : ∀ u, let L := S.localPiece u
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b)
    (positive : 0 < d) :
    ∃ N : Competitor w, N.graph = S ∧ N.degree = M.degree * d := by
  obtain ⟨F,foldedInjective⟩ := chain.foldImmersion_injective D
  let Q := source.trans F.projection
  have essential (u : S.V) : Function.Injective (Q.loopMap u) := by
    change Function.Injective ((source.trans F.projection).loopMap u)
    rw [Projection.loopMap_trans]
    exact (foldedInjective (source.vertexMap u)).comp (injective u)
  have degree (t : Tag w) : Nat.card {v : S.V // t ∈ S.used v} = M.degree * d :=
    (Q.phase_count t).trans ((F.cover.phase_count t).trans
      (congrArg (fun n => n * d) (M.middle_degree t)))
  exact exists_competitor_of_projection Q essential (F.immersion.folded_labels M.middle_folded)
    read visited links (M.degree * d) (Nat.mul_pos M.positive positive) degree

include chain D in
/-- With a locally irreducible source having the same Euler defect
as the replacement, the maximal origami bounds that replacement. -/
theorem compare_replacement
    (maximal : ∀ N : Competitor w, (N.graph.eulerDefect : ℚ) / N.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree)
    (source : S.Projection W) (injective : ∀ u, Function.Injective (source.loopMap u))
    (read : S.EdgesRead) (visited : ∀ u, ∃ s, S.vertex s = u)
    (links : ∀ u, let L := S.localPiece u
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b)
    (defect : S.eulerDefect = W.eulerDefect) (positive : 0 < d) :
    W.eulerDefect ≤ (d : ℤ) * U.eulerDefect := by
  obtain ⟨N,graph,sheets⟩ := M.realize_replacement chain D source injective read visited links positive
  have bound := maximal N
  rw [graph,sheets,defect] at bound
  have old : (0 : ℚ) < M.degree := by exact_mod_cast M.positive
  have scaled : (0 : ℚ) < ↑(M.degree * d) := by exact_mod_cast Nat.mul_pos M.positive positive
  have product := (div_le_div_iff₀ scaled old).mp bound
  have same : (W.eulerDefect : ℚ) * M.degree ≤ ((d : ℚ) * (M.graph.eulerDefect : ℚ)) * M.degree := by
    simpa only [Nat.cast_mul,mul_left_comm,mul_assoc,mul_comm] using product
  have inequality := (mul_le_mul_iff_of_pos_right old).mp same
  rw [← M.middle_defect,← chain.preserves_defect] at inequality
  exact_mod_cast inequality

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.unfold_middle
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.realize_replacement
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.compare_replacement
