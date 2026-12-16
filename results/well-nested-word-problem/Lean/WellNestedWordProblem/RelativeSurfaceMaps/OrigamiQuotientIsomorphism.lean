import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectionIsomorphism

/-! Identify origami quotients using maps of their incidence components. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon

variable {I E : Type} {w : Multiword I E} {H K : PeripheralGraph w}
variable {A : Origami H} {B : Origami K}

/-- Equivalences of the two incidence component sets which commute with a
projection identify the quotients, including their marked visits. -/
theorem quotient_isomorphism_of_components (P : Projection H K)
    (localA : A.Global) (separatedA : A.SeparatesVisits)
    (localB : B.Global) (separatedB : B.SeparatesVisits)
    (vertices : A.VertexComponent ≃ B.VertexComponent) (edges : A.EdgeComponent ≃ B.EdgeComponent)
    (vertex_mk : ∀ v, vertices (A.vertexComponent v) = B.vertexComponent (P.vertexMap v))
    (edge_mk : ∀ d, edges (A.edgeComponent d) = B.edgeComponent (P.dartMap d)) :
    ∃ R : Projection (A.quotient localA separatedA) (B.quotient localB separatedB),
      Function.Bijective R.vertexMap ∧ Function.Bijective R.edgeMap ∧
        (A.projection localA separatedA).trans R = P.trans (B.projection localB separatedB) := by
  have labels (c : A.EdgeComponent) : B.edgeLabel (edges c) = A.edgeLabel c := by
    obtain ⟨d, rfl⟩ := A.edgeComponent_surjective c
    rw [edge_mk, B.edgeLabel_mk, A.edgeLabel_mk]
    exact Prod.ext (P.label d.1) rfl
  let positive : A.PositiveEdge ≃ B.PositiveEdge :=
    Equiv.subtypeEquiv edges fun c => by rw [labels]
  have positive_mk (e : H.E') : positive (A.positiveEdge e) = B.positiveEdge (P.edgeMap e) :=
    Subtype.ext (edge_mk (e,true))
  let R : Projection (A.quotient localA separatedA) (B.quotient localB separatedB) := {
    vertexMap := vertices
    edgeMap := positive
    visitMap := P.visitMap
    source := by
      intro c
      obtain ⟨e, rfl⟩ := A.positiveEdge_surjective c
      change vertices (A.quotientSource localA (A.positiveEdge e)) = B.quotientSource localB
        (positive (A.positiveEdge e))
      rw [A.source_positiveEdge, positive_mk, B.source_positiveEdge, vertex_mk]
      exact congrArg B.vertexComponent (P.source e)
    target := by
      intro c
      obtain ⟨e, rfl⟩ := A.positiveEdge_surjective c
      change vertices (A.quotientTarget localA (A.positiveEdge e)) = B.quotientTarget localB
        (positive (A.positiveEdge e))
      rw [A.target_positiveEdge, positive_mk, B.target_positiveEdge, vertex_mk]
      exact congrArg B.vertexComponent (P.target e)
    label e := congrArg Prod.fst (labels e.val)
    next := P.next
    phase := P.phase
    dart s := by
      change (positive (A.positiveEdge (H.dart s).1),(H.dart s).2) = B.quotientDart (K.dart (P.visitMap s))
      rw [positive_mk]
      exact congrArg B.quotientDart (P.dart s)
  }
  exact ⟨R, vertices.bijective, positive.bijective,
    Projection.equal_of_maps (funext vertex_mk) (funext positive_mk) (Equiv.ext fun _ => rfl)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.quotient_isomorphism_of_components
