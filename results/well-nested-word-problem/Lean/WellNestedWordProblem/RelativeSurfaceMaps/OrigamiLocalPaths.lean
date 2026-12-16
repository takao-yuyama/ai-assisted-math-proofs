import WellNestedWordProblem.RelativeSurfaceMaps.Origami

/-! Paths between origins of open-equivalent darts. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

abbrev VertexNode (a : Lit H.E') : H.V ⊕ A.Closed :=
  .inl (initialEnd H.src H.dst a)

/-- The vertex forest has a path between the origins of two
open-equivalent darts. -/
noncomputable def openPath (loc : A.Local) {a b : Lit H.E'} (same : A.openSetoid.r a b) :
    A.vertexIncidence.graph.Path (A.VertexNode a) (A.VertexNode b) := by
  classical
  have reachable : A.vertexIncidence.graph.Reachable (A.VertexNode a) (A.VertexNode b) :=
    ConnectedComponent.exact (A.global_of_local loc a b same)
  exact reachable.some.toPath

/-- The unique path between origins avoids every physical dart of
their open class. -/
theorem openPath_avoids (essential : A.Essential) {a b e : Lit H.E'}
    (same : A.openSetoid.r a b) (ea : A.openSetoid.r e a) :
    A.vertexIncidence.physicalEdge e ∉ (A.openPath essential.local_consistency same).val.edges := by
  classical
  let B := A.vertexIncidence
  have reachable : (B.without e).graph.Reachable (A.VertexNode a) (A.VertexNode b) :=
    ConnectedComponent.exact
      (essential.local_consistency e a b ea (A.openSetoid.iseqv.trans ea same))
  let path := reachable.some.toPath
  let h := B.without_le e
  let lifted : B.graph.Path (A.VertexNode a) (A.VertexNode b) :=
    ⟨path.val.mapLe h, Walk.IsPath.map (fun _ _ eq => eq) path.property⟩
  have samePath : A.openPath essential.local_consistency same = lifted :=
    (essential.vertexForest.acyclic.subsingleton_path _ _).elim _ _
  rw [samePath]
  change B.physicalEdge e ∉ (path.val.mapLe h).edges
  rw [Walk.edges_mapLe_eq_edges]
  exact fun member => B.physicalEdge_notMem_without essential.vertexForest e
    (path.val.edges_subset_edgeSet member)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.openPath_avoids
