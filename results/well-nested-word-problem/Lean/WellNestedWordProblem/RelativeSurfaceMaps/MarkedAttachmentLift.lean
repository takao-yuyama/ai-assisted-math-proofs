import WellNestedWordProblem.RelativeSurfaceMaps.LiftedAttachmentForest
import WellNestedWordProblem.RelativeSurfaceMaps.VisitCover
import WellNestedWordProblem.RelativeSurfaceMaps.MaximumProjection

/-! Lift the two chosen positions of every original attachment.
The same sheet index at the two ends specifies their pairing. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover

open WellNestedWordProblem.GraphPair.Whitehead

variable {I E X : Type} {w : Multiword I E} {H G : PeripheralGraph w} {d : ℕ}
variable (C : VisitCover H G d) (A : AttachmentForest X G.V)

/-- Each lifted attachment lies at a lift of its actual peripheral
position. Separation of marked visits makes both ends injective on
the sheets of that attachment. -/
def liftAttachments (left right : X → G.Visit)
    (left_site : ∀ e, G.vertex (left e) = A.child e)
    (right_site : ∀ e, G.vertex (right e) = A.parent e) : A.Lift H.V d where
  vertexMap := C.vertexMap
  child e i := H.vertex (C.visit (left e) i)
  parent e i := H.vertex (C.visit (right e) i)
  child_projects e i := (C.visit_site (left e) i).trans (left_site e)
  parent_projects e i := (C.visit_site (right e) i).trans (right_site e)
  child_injective e := C.lift_vertex_injective (left e)
  parent_injective e := C.lift_vertex_injective (right e)

/-- Choose the peripheral positions when each attachment vertex is
visited by a boundary circuit. -/
noncomputable def liftVisitedAttachments (visited : ∀ v : G.V, ∃ s : G.Visit, G.vertex s = v) :
    A.Lift H.V d :=
  C.liftAttachments A (fun e => (visited (A.child e)).choose)
    (fun e => (visited (A.parent e)).choose)
    (fun e => (visited (A.child e)).choose_spec)
    (fun e => (visited (A.parent e)).choose_spec)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover

namespace WellNestedWordProblem.GraphPair.Whitehead.Realization

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

variable {I E X : Type} [Fintype I] [Fintype E] {w : Multiword I E}
variable (M : Realization w) {H : PeripheralGraph w} {d : ℕ}

/-- The actual source of a catalogue realization supplies its
attachment positions. -/
noncomputable def liftSourceAttachments (C : VisitCover H M.sourcePeripheral d)
    (A : AttachmentForest X M.sourcePeripheral.V) : A.Lift H.V d :=
  C.liftVisitedAttachments A M.sourcePeripheral_has_visit

end WellNestedWordProblem.GraphPair.Whitehead.Realization

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.liftAttachments
#print axioms WellNestedWordProblem.GraphPair.Whitehead.Realization.liftSourceAttachments
