import WellNestedWordProblem.RelativeSurfaceMaps.LiftedPeripheralFold
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldFinite

/-! Carry the rank-preserving folds of an unfolding through an
immersion. Its factorization retains the marked visits and the
actual maps of vertices and edges. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

namespace FoldPairs

variable {H : PeripheralGraph w} {X : Type} (F : FoldPairs H X)

theorem vertex_surjective : Function.Surjective F.projection.vertexMap := by
  intro u
  change F.vertices.Root at u
  exact ⟨u.val,F.vertices.terminal_root u⟩

theorem edge_surjective : Function.Surjective F.projection.edgeMap := by
  intro e
  change F.edges.Root at e
  exact ⟨e.val,F.edges.terminal_root e⟩

end FoldPairs

structure ImmersionFactorization {H U G : PeripheralGraph w} {d : ℕ}
    (P : Projection U G) {C : VisitCover H U d} (D : C.Immersion) where
  graph : PeripheralGraph w
  projection : Projection H graph
  cover : VisitCover graph G d
  immersion : cover.Immersion
  vertices : Function.Surjective projection.vertexMap
  edges : Function.Surjective projection.edgeMap
  defect : graph.eulerDefect = H.eulerDefect
  vertex : ∀ v, cover.vertexMap (projection.vertexMap v) = P.vertexMap (C.vertexMap v)
  edge : ∀ e, immersion.edgeMap (projection.edgeMap e) = P.edgeMap (D.edgeMap e)
  visit : ∀ s, cover.visitMap (projection.visitMap s) = P.visitMap (C.visitMap s)

namespace Unfolding

variable {U G : PeripheralGraph w} {P : Projection U G} (chain : Unfolding P)

include chain in
/-- Factor the composition of an immersion and the projection of an
unfolding, preserving Euler defect and all peripheral covering fibres. -/
theorem foldImmersion :
    ∀ {H : PeripheralGraph w} {d : ℕ} {C : VisitCover H U d} (D : C.Immersion),
      Nonempty (ImmersionFactorization P D) := by
  induction chain with
  | refl =>
    intro H d C D
    exact ⟨⟨H,Projection.id H,C,D,Function.surjective_id,Function.surjective_id,rfl,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  | step B _ ih =>
    intro H d C D
    obtain ⟨F⟩ := ih D
    let S := B.liftedFold F.immersion
    exact ⟨⟨S.graph,F.projection.trans S.projection,B.foldedCover F.immersion,
      B.foldedImmersion F.immersion,S.vertex_surjective.comp F.vertices,S.edge_surjective.comp F.edges,
      S.graph_defect.trans F.defect,
      fun v => (B.foldedVertex F.immersion (F.projection.vertexMap v)).trans (congrArg B.projection.vertexMap (F.vertex v)),
      fun e => (B.foldedEdge F.immersion (F.projection.edgeMap e)).trans (congrArg B.projection.edgeMap (F.edge e)),
      fun s => (B.foldedVisit F.immersion (F.projection.visitMap s)).trans (congrArg B.projection.visitMap (F.visit s))⟩⟩

include chain in
theorem preserves_defect : U.eulerDefect = G.eulerDefect := by
  induction chain with
  | refl => rfl
  | step C _ ih => exact ih.trans C.graph_defect

end Unfolding

namespace Projection

variable {H G : PeripheralGraph w} (P : Projection H G)

theorem image_edgesRead (onto : Function.Surjective P.edgeMap) (read : H.EdgesRead) :
    G.EdgesRead := by
  intro e
  obtain ⟨f,rfl⟩ := onto e
  obtain ⟨s,at_⟩ := read f
  exact ⟨P.visitMap s,(congrArg Prod.fst (P.dart s)).symm.trans (congrArg P.edgeMap at_)⟩

theorem image_vertices_visited (onto : Function.Surjective P.vertexMap)
    (visited : ∀ u : H.V, ∃ s, H.vertex s = u) (v : G.V) : ∃ s, G.vertex s = v := by
  obtain ⟨u,rfl⟩ := onto v
  obtain ⟨s,at_⟩ := visited u
  exact ⟨P.visitMap s,(P.vertex s).symm.trans (congrArg P.vertexMap at_)⟩

end Projection

namespace VisitCover.Immersion

variable {H G : PeripheralGraph w} {d : ℕ} {C : VisitCover H G d} (D : C.Immersion)

include D in
theorem folded_labels (folded : Folded G.src G.dst G.label) : Folded H.src H.dst H.label := by
  constructor
  · intro e f label site
    have equal := folded.outgoing (D.edgeMap e) (D.edgeMap f)
      ((D.label e).symm.trans (label.trans (D.label f)))
      ((D.source e).symm.trans ((congrArg C.vertexMap site).trans (D.source f)))
    exact D.folded.outgoing e f equal site
  · intro e f label site
    have equal := folded.incoming (D.edgeMap e) (D.edgeMap f)
      ((D.label e).symm.trans (label.trans (D.label f)))
      ((D.target e).symm.trans ((congrArg C.vertexMap site).trans (D.target f)))
    exact D.folded.incoming e f equal site

end VisitCover.Immersion
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Unfolding.foldImmersion
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Unfolding.preserves_defect
