import WellNestedWordProblem.RelativeSurfaceMaps.FirstPhaseCircuits
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralValence

/-! Physical circuit words of a marked graph are cyclically reduced
whenever the peripheral visits make no backtracking turns. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

private theorem cyclicallyReduced_of_turns {A : Type} (word : Word A)
    (turns : ∀ k : Fin word.length, flip (word.get k) ≠ word.get (finRotate _ k)) :
    FreeGroup.IsCyclicallyReduced word := by
  have signs (k : Fin word.length) :
      (word.get k).1 = (word.get (finRotate _ k)).1 →
        (word.get k).2 = (word.get (finRotate _ k)).2 := by
    intro names
    by_contra different
    have bit : Bool.not (word.get k).2 = (word.get (finRotate _ k)).2 := by
      cases a : (word.get k).2 <;> cases b : (word.get (finRotate _ k)).2 <;>
        simp_all
    exact turns k (Prod.ext names bit)
  refine ⟨List.isChain_iff_getElem.mpr ?_,?_⟩
  · intro n inside
    let k : Fin word.length := ⟨n,by omega⟩
    have next : finRotate word.length k = ⟨n+1,inside⟩ :=
      Fin.ext ((WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_val k).trans (Nat.mod_eq_of_lt inside))
    have pair := signs k
    rw [next] at pair
    simpa only [List.get_eq_getElem] using pair
  · cases word with
    | nil => simp
    | cons a ds =>
      intro x hx y hy
      let word : Word A := a :: ds
      let last : Fin word.length := ⟨ds.length,by simp [word]⟩
      let first : Fin word.length := ⟨0,by simp [word]⟩
      have rotate : finRotate word.length last = first := Fin.ext (by
        rw [WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_val]
        change (ds.length + 1) % (ds.length + 1) = 0
        exact Nat.mod_self _)
      have atLast : word.getLast? = some (word.get last) := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_getElem last.isLt
      have atHead : word.head? = some (word.get first) := rfl
      have x_eq : x = word.get last := Option.some.inj ((Option.mem_def.mp hx).symm.trans atLast)
      have y_eq : y = word.get first := Option.some.inj ((Option.mem_def.mp hy).symm.trans atHead)
      rw [x_eq,y_eq]
      have pair := signs last
      change (word.get last).1 = (word.get (finRotate word.length last)).1 →
        (word.get last).2 = (word.get (finRotate word.length last)).2 at pair
      rwa [rotate] at pair

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J)

/-- No backtracking at actual visits includes the last-to-first turn
of every circuit, so its literal word can be used for a core graph. -/
theorem word_cyclicallyReduced (reduced : G.NoBacktracking) (j : J) :
    FreeGroup.IsCyclicallyReduced (mark.word j) := by
  apply cyclicallyReduced_of_turns
  intro k
  let a : Tag mark.word := ⟨j,k⟩
  have no := reduced (G.next (mark.tagVisit a))
  change flip (G.dart (G.next.symm (G.next (mark.tagVisit a)))) ≠
    G.dart (G.next (mark.tagVisit a)) at no
  rw [G.next.symm_apply_apply,← mark.tagVisit_next,mark.tagVisit_dart,mark.tagVisit_dart] at no
  exact no

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (positive : ∀ i, 0 < (w i).length)

/-- Each marked circuit completes a positive number of laps of a
nonempty peripheral word. -/
theorem firstPhaseMarking_nonempty (j : G.FirstCircuits positive) :
    (G.firstPhaseMarking positive).word j ≠ [] :=
  List.length_pos_iff.mp (by
    rw [(G.firstPhaseMarking positive).word_length]
    exact Nat.mul_pos (G.circuitDegree_pos positive j) (positive j.1))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.word_cyclicallyReduced
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.firstPhaseMarking_nonempty
