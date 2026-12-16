import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiLocalPaths
import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteDeletion

/-! When distinct darts share a closed class, paths on one side of the
fold avoid the entire open class on the other side. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

/-- The strengthening of local consistency needed when the open
classes of two reverse darts are merged. -/
theorem openPath_avoids_adjacent_class (essential : A.Essential) {r s a e : Lit H.E'}
    (closed : A.closedClass r = A.closedClass s) (different : r ≠ s)
    (ra : A.openSetoid.r r a) (se : A.openSetoid.r s e) :
    A.vertexIncidence.physicalEdge e ∉ (A.openPath essential.local_consistency ra).val.edges := by
  classical
  let B := A.vertexIncidence
  let p := (A.openPath essential.local_consistency ra).val
  have absentR : B.physicalEdge r ∉ p.edges :=
    A.openPath_avoids essential ra (A.openSetoid.iseqv.refl r)
  have cutR : ¬ (B.graph.deleteEdges {B.physicalEdge r}).Reachable
      (A.VertexNode r) (.inr (A.closedClass s)) := by
    rw [← B.without_eq_deleteEdges essential.vertexForest r, ← closed]
    exact B.separated_without essential.vertexForest r
  have absentS : B.physicalEdge s ∉ p.edges := by
    intro used
    have onPath : Sum.inr (A.closedClass s) ∈ p.support :=
      p.snd_mem_support_of_mem_edges used
    exact absentR (p.edges_takeUntil_subset_edges onPath
      ((p.takeUntil _ onPath).mem_edges_of_not_reachable_deleteEdges cutR))
  have side (u : Lit H.E') :
      ¬ (B.without s).graph.Reachable (A.VertexNode r) (A.VertexNode u) →
        ¬ (B.graph.deleteEdges {B.physicalEdge s}).Reachable (A.VertexNode r) (A.VertexNode u) := by
    rw [B.without_eq_deleteEdges essential.vertexForest s]
    exact id
  have cannotFollow : ¬ (B.without s).graph.Reachable (A.VertexNode r) (A.VertexNode e) := by
    intro conn
    have toClosed : (B.without s).graph.Reachable (A.VertexNode r) (.inr (A.closedClass s)) := by
      rw [← closed]
      exact ((B.without s).edge_adj ⟨r, different⟩).reachable
    have localReach : (B.without s).graph.Reachable (A.VertexNode s) (A.VertexNode e) :=
      ConnectedComponent.exact
        (essential.local_consistency s s e (A.openSetoid.iseqv.refl s) se)
    exact B.separated_without essential.vertexForest s (localReach.trans (conn.symm.trans toClosed))
  intro used
  have onPath : A.VertexNode e ∈ p.support := p.fst_mem_support_of_mem_edges used
  exact absentS (p.edges_takeUntil_subset_edges onPath
    ((p.takeUntil _ onPath).mem_edges_of_not_reachable_deleteEdges (side e cannotFollow)))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.openPath_avoids_adjacent_class
