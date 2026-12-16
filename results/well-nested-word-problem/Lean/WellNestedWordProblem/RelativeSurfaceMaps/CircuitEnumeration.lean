import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedMarkings

/-! A marking lists each peripheral circuit with a chosen starting
position. The circuit slots enumerate the visits exactly once. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E J : Type} {w : Multiword I E}

structure CircuitMarking (G : PeripheralGraph w) (J : Type) where
  start : J → G.Visit
  length : J → ℕ
  closed : ∀ j, G.next^[length j] (start j) = start j
  slots : (Σ j, Fin (length j)) ≃ G.Visit
  slot_eq : ∀ (j : J) (p : Fin (length j)),
    slots ⟨j,p⟩ = G.next^[p.val] (start j)

namespace CircuitMarking

variable {G H : PeripheralGraph w} (mark : CircuitMarking G J)

abbrev word (j : J) : Word G.E' := G.visitWord (mark.start j) (mark.length j)
abbrev vertex (j : J) : G.V := G.vertex (mark.start j)

theorem trace (j : J) : Trace G.src G.dst (mark.vertex j) (mark.word j) (mark.vertex j) := by
  simpa only [mark.closed j] using G.visit_path (mark.start j) (mark.length j)

theorem word_length (j : J) : (mark.word j).length = mark.length j := by
  simp [visitWord]

theorem word_get (j : J) (p : Fin (mark.length j)) :
    (mark.word j).get (Fin.cast (mark.word_length j).symm p) = G.dart (mark.slots ⟨j,p⟩) := by
  simp [visitWord,mark.slot_eq]

/-- A projection bijective on visits transports the whole list of
peripheral circuits, retaining the number and order of their slots. -/
def lift (P : Projection H G) : CircuitMarking H J where
  start j := P.visitMap.symm (mark.start j)
  length := mark.length
  closed j := by
    apply P.visitMap.injective
    rw [P.visit_iterate, Equiv.apply_symm_apply, mark.closed]
  slots := mark.slots.trans P.visitMap.symm
  slot_eq j p := by
    apply P.visitMap.injective
    change P.visitMap (P.visitMap.symm (mark.slots ⟨j,p⟩)) =
      P.visitMap (H.next^[p.val] (P.visitMap.symm (mark.start j)))
    rw [P.visit_iterate, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mark.slot_eq]

theorem lift_start (P : Projection H G) (j : J) :
    P.visitMap ((mark.lift P).start j) = mark.start j := P.visitMap.apply_symm_apply _

theorem lift_word (P : Projection H G) (j : J) :
    ((mark.lift P).word j).map P.dartMap = mark.word j := by
  change (H.visitWord ((mark.lift P).start j) (mark.length j)).map P.dartMap = _
  rw [P.map_visitWord, mark.lift_start]

end CircuitMarking
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.lift_word
