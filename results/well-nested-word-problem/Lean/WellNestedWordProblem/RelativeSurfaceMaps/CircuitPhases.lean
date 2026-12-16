import WellNestedWordProblem.RelativeSurfaceMaps.CircuitEnumeration
import WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases
import Mathlib.Data.Fin.Tuple.Take

/-! The tags of the physical circuit words are precisely the original
peripheral visits. This identification commutes with cyclic advance
and reads the same physical dart. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open Function WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J)

/-- Read the position of a letter in a circuit as its actual visit. -/
def tagVisit : Tag mark.word ≃ G.Visit :=
  (Equiv.sigmaCongrRight (fun j => finCongr (mark.word_length j))).trans mark.slots

theorem tagVisit_iterate (j : J) (k : Fin (mark.word j).length) :
    mark.tagVisit ⟨j,k⟩ = G.next^[k.val] (mark.start j) :=
  mark.slot_eq j (Fin.cast (mark.word_length j) k)

theorem tagVisit_next (a : Tag mark.word) :
    mark.tagVisit (cyclicNext mark.word a) = G.next (mark.tagVisit a) := by
  rcases a with ⟨j,k⟩
  change mark.tagVisit ⟨j,finRotate _ k⟩ = G.next (mark.tagVisit ⟨j,k⟩)
  rw [mark.tagVisit_iterate,mark.tagVisit_iterate]
  have next := (Function.iterate_succ_apply' (⇑G.next) k.val (mark.start j)).symm
  rw [next,WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_val]
  by_cases early : k.val + 1 < (mark.word j).length
  · rw [Nat.mod_eq_of_lt early]
  · have last : k.val + 1 = (mark.word j).length := by have := k.isLt; omega
    have full := last.trans (mark.word_length j)
    calc
      _ = mark.start j := by
        have remainder : (k.val + 1) % (mark.word j).length = 0 := by rw [last,Nat.mod_self]
        rw [remainder,iterate_zero_apply]
      _ = G.next^[k.val + 1] (mark.start j) :=
        (mark.closed j).symm.trans (congrArg (fun n => G.next^[n] (mark.start j)) full.symm)

theorem tagVisit_dart (a : Tag mark.word) :
    G.dart (mark.tagVisit a) = cyclicDir mark.word a := by
  rcases a with ⟨j,k⟩
  change G.dart (mark.slots ⟨j,Fin.cast (mark.word_length j) k⟩) = (mark.word j).get k
  exact (mark.word_get j (Fin.cast (mark.word_length j) k)).symm

theorem tagVisit_prefix (j : J) (k : Fin (mark.word j).length) :
    Trace G.src G.dst (mark.vertex j) ((mark.word j).take k.val) (G.vertex (mark.tagVisit ⟨j,k⟩)) := by
  have size : k.val ≤ mark.length j := by rw [← mark.word_length]; exact k.isLt.le
  have words : (mark.word j).take k.val = G.visitWord (mark.start j) k.val := by
    change (List.ofFn (fun i : Fin (mark.length j) => G.dart (G.next^[i.val] (mark.start j)))).take k.val =
      List.ofFn (fun i : Fin k.val => G.dart (G.next^[i.val] (mark.start j)))
    rw [← Fin.ofFn_take_eq_take_ofFn size]
    rfl
  rw [words,mark.tagVisit_iterate]
  exact G.visit_path (mark.start j) k.val

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.tagVisit_next
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.tagVisit_prefix
