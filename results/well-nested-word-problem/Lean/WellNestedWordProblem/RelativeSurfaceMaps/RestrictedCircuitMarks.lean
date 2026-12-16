import WellNestedWordProblem.RelativeSurfaceMaps.RestrictLoopGroups
import WellNestedWordProblem.RelativeSurfaceMaps.CompetitorRelativeMaps

/-! Restrict a peripheral marking to a component without changing the
starts, lengths or physical words of the circuits it contains. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (S : Set G.V) (closed : G.EdgeClosed S)

theorem restrict_iterate (s : (G.restrict S closed).Visit) (n : ℕ) :
    (((G.restrict S closed).next^[n]) s).val = G.next^[n] s.val :=
  (show Semiconj (Subtype.val : (G.restrict S closed).Visit → G.Visit)
    (G.restrict S closed).next G.next from fun _ => rfl).iterate_right n s

include closed in
theorem vertex_iterate_mem (s : G.Visit) (n : ℕ) :
    G.vertex s ∈ S ↔ G.vertex (G.next^[n] s) ∈ S := by
  have walk := G.visit_path s n
  constructor
  · intro here
    obtain ⟨there,_,_,_⟩ := G.restrict_trace S closed walk here
    exact there
  · intro here
    obtain ⟨there,_,_,_⟩ := G.restrict_trace S closed (reverse_trace G.src G.dst walk) here
    exact there

namespace CircuitMarking

variable {G} {J : Type} (mark : CircuitMarking G J)

private def restrictedIndices :
    (Σ j : {j : J // mark.vertex j ∈ S}, Fin (mark.length j.val)) ≃
      {p : (Σ j : J, Fin (mark.length j)) // mark.vertex p.1 ∈ S} where
  toFun p := ⟨⟨p.1.val,p.2⟩,p.1.property⟩
  invFun p := ⟨⟨p.val.1,p.property⟩,p.val.2⟩
  left_inv := by rintro ⟨⟨j,h⟩,k⟩; rfl
  right_inv := by rintro ⟨⟨j,k⟩,h⟩; rfl

include closed in
private theorem slot_in_region (p : Σ j : J, Fin (mark.length j)) :
    mark.vertex p.1 ∈ S ↔ G.vertex (mark.slots p) ∈ S := by
  obtain ⟨j,k⟩ := p
  rw [mark.slot_eq]
  exact G.vertex_iterate_mem S closed (mark.start j) k.val

/-- All positions of each retained circuit lie in the region. The
same physical start and number of positions give its restricted mark. -/
noncomputable def restrict :
    CircuitMarking (G.restrict S closed) {j : J // mark.vertex j ∈ S} where
  start j := ⟨mark.start j.val,j.property⟩
  length j := mark.length j.val
  closed j := Subtype.ext ((G.restrict_iterate S closed _ _).trans (mark.closed j.val))
  slots := (mark.restrictedIndices S).trans (mark.slots.subtypeEquiv (mark.slot_in_region S closed))
  slot_eq j k := by
    apply Subtype.ext
    let r : (G.restrict S closed).Visit := ⟨mark.start j.val,j.property⟩
    exact (mark.slot_eq j.val k).trans (G.restrict_iterate S closed r k.val).symm

/-- The literal word of a restricted circuit is its old word, with
each restricted physical edge read by its original name. -/
theorem restrict_word (j : {j : J // mark.vertex j ∈ S}) :
    rename (Subtype.val : (G.restrict S closed).E' → G.E') ((mark.restrict S closed).word j) =
      mark.word j.val := by
  let s : (G.restrict S closed).Visit := ⟨mark.start j.val,j.property⟩
  let name : (G.restrict S closed).E' → G.E' := Subtype.val
  change (List.ofFn (fun k : Fin (mark.length j.val) =>
    (G.restrict S closed).dart ((G.restrict S closed).next^[k.val] s))).map
    (fun d => (name d.1,d.2)) =
      List.ofFn (fun k : Fin (mark.length j.val) => G.dart (G.next^[k.val] (mark.start j.val)))
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  change G.dart (((G.restrict S closed).next^[k.val] s).val) =
    G.dart (G.next^[k.val] (mark.start j.val))
  exact congrArg G.dart (G.restrict_iterate S closed s k.val)

end CircuitMarking

/-- The marked circuits used by the relative maps, now on the actual
connected part of the graph. -/
noncomputable def componentMarking (positive : ∀ i, 0 < (w i).length) (c : Cluster G.src G.dst) :
    CircuitMarking (G.connectedPart c) (G.ComponentCircuits positive c) :=
  (G.firstPhaseMarking positive).restrict _ (G.componentClosed c)

theorem componentMarking_word (positive : ∀ i, 0 < (w i).length) (c : Cluster G.src G.dst)
    (j : G.ComponentCircuits positive c) :
    rename (Subtype.val : (G.connectedPart c).E' → G.E') ((G.componentMarking positive c).word j) =
      (G.firstPhaseMarking positive).word j.val :=
  (G.firstPhaseMarking positive).restrict_word _ (G.componentClosed c) j

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.restrict
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.restrict_word
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.componentMarking_word
