import WellNestedWordProblem.RelativeSurfaceMaps.SeparateWhiteheadVertices
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralConnectedPart
import WellNestedWordProblem.RelativeSurfaceMaps.ExactAttachmentForest
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeGraphFamilyCover

/-! Recover the unfolded graph by attaching the actual connected
components obtained by separating its Whitehead vertices. Any one
of these components can be handed to the replacement theorem. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} {w : Multiword I E}

/-- All the connected components other than the selected component,
with their respective peripheral visits. -/
def otherConnectedParts (K : PeripheralGraph w) (c : Cluster K.src K.dst) : PeripheralGraph w :=
  K.restrict ({v | component K.src K.dst v = c}ᶜ) (EdgeClosed.compl K (K.componentClosed c))

/-- A presentation of a marked graph by attaching the two prescribed
parts at vertices. The visits identify the positions at which to lift
the attachments in a replacement. -/
structure WedgePresentation (A B Q : PeripheralGraph w) where
  Attachments : Type
  forest : AttachmentForest Attachments (A.disjointSum B).V
  projection : Projection (A.disjointSum B) Q
  onto : Function.Surjective projection.vertexMap
  fibers : ∀ u v, projection.vertexMap u = projection.vertexMap v ↔ forest.terminal u = forest.terminal v
  edges : Function.Bijective projection.edgeMap
  visited : ∀ v, ∃ s, (A.disjointSum B).vertex s = v

theorem WedgePresentation.defect {A B Q : PeripheralGraph w} (D : WedgePresentation A B Q) :
    Q.eulerDefect = A.eulerDefect + B.eulerDefect + Nat.card D.Attachments := by
  rw [D.forest.originalWedge_defect D.projection D.onto D.fibers D.edges,disjointSum_defect]

variable [Fintype I] (G : PeripheralGraph w) (read : G.EdgesRead)

local notation "H" => G.splitWhitehead read

noncomputable def splitWhiteheadWedge
    (visited : ∀ v : G.V, ∃ s, G.vertex s = v) (c : Cluster (H).src (H).dst) :
    WedgePresentation ((H).connectedPart c) ((H).otherConnectedParts c) G := by
  let S : Set (H).V := {v | component (H).src (H).dst v = c}
  let closed : (H).EdgeClosed S := (H).componentClosed c
  let pieces := ((H).connectedPart c).disjointSum ((H).otherConnectedParts c)
  let T : Projection pieces H := (H).restrictionProjection S closed
  let Q := G.splitWhiteheadProjection read
  let P := T.trans Q
  have vertexBijective : Function.Bijective T.vertexMap := (H).restriction_vertices_bijective S closed
  have onto : Function.Surjective P.vertexMap :=
    (G.splitWhiteheadProjection_surjective read visited).comp vertexBijective.surjective
  have edges : Function.Bijective P.edgeMap :=
    (Function.bijective_id : Function.Bijective Q.edgeMap).comp ((H).restriction_edges_bijective S closed)
  let F := AttachmentForest.ofSurjection P.vertexMap onto
  have fibres := AttachmentForest.ofSurjection_exact P.vertexMap onto
  have every := T.visited_of_vertex_injective vertexBijective.injective (G.splitWhitehead_vertices_visited read)
  exact ⟨_,F,P,onto,fibres,edges,every⟩

/-- The forest and the vertices used by the replacement for a
connected component are supplied by the physical vertex splitting. -/
theorem replaceWhiteheadComponent
    (visited : ∀ v : G.V, ∃ s, G.vertex s = v) (c : Cluster (H).src (H).dst)
    {J : Type} [Fintype J] [DecidableEq ((H).connectedPart c).E']
    (mark : CircuitMarking ((H).connectedPart c) J)
    (t : Choice ((H).connectedPart c).src ((H).connectedPart c).dst)
    (S : FreePairFamily (mark.basedTarget t))
    (reduced : ∀ j, FreeGroup.IsCyclicallyReduced (mark.word j))
    (nonempty : ∀ j, mark.word j ≠ [])
    (improvement : (S.sheets : ℤ) * ((Nat.card (NonTree t) : ℤ) - 1) < S.defect) :
    ∃ W : PeripheralGraph w, ∃ C : VisitCover W G S.sheets,
      Nonempty C.Immersion ∧ (S.sheets : ℤ) * G.eulerDefect < W.eulerDefect := by
  let D := G.splitWhiteheadWedge read visited c
  exact mark.replaceByFamily t S reduced nonempty D.forest D.projection D.onto D.fibers D.edges
    D.visited improvement

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.splitWhiteheadWedge
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.replaceWhiteheadComponent
