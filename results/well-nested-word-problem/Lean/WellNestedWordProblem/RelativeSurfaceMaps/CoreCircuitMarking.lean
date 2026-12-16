import WellNestedWordProblem.RelativeSurfaceMaps.CircuitEnumeration
import WellNestedWordProblem.RelativeSurfaceMaps.MarkedCoreSupport
import WNSurfaceGraphCyclicRead

/-! For a marked Schreier core the circuit list from the physical
traces is exactly the circuit enumeration used by unfolding. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

open Function WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Ribbon Fin.NatCast

variable {I J A E : Type} {target : I → FreeGroup E} {rim : J → FreeGroup A}
variable {f : Hom target rim} {word : I → Word E} {M : CoreModel f.hom.range}
variable (T : PhaseTracks f word M)

/-- The graph of one marked core with its actual peripheral visits. -/
def circuitGraph (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i)) : PeripheralGraph word where
  V := M.V
  E' := M.E
  Visit := T.Visit
  src := M.src
  dst := M.dst
  label := M.label
  next := T.next
  dart := T.dart
  phase := T.phase
  step := T.step
  phase_next := T.phase_next
  dart_label := T.dart_label
  separated := T.separated reads live

theorem core_preconnected (M : CoreModel f.hom.range) : (links M.src M.dst).Preconnected := by
  have fromRoot (v : M.V) : (links M.src M.dst).Reachable M.tree.tree.root v := by
    obtain ⟨p,walk,_⟩ := gauge_path M.src M.dst id M.tree v
    exact WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.connected M.src M.dst id ⟨p,walk,rfl⟩
  exact fun u v => (fromRoot u).symm.trans (fromRoot v)

theorem next_inside (j : J) (n : ℕ) (i : Fin (T.edges j).length) :
    T.next^[n] ⟨j,i⟩ = (⟨j,(finRotate (T.edges j).length)^[n] i⟩ : T.Visit) :=
  ((show Semiconj (fun k : Fin (T.edges j).length => (⟨j,k⟩ : T.Visit))
      (finRotate (T.edges j).length) T.next from fun _ => rfl).iterate_right n i).symm

theorem trace_length_pos (nonempty : ∀ i, word i ≠ []) (j : J) : 0 < (T.edges j).length := by
  rw [T.width,WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.length]
  exact Nat.mul_pos (f.positive j) (List.length_pos_iff.mpr (nonempty _))

def circuitMarking (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i)) (nonempty : ∀ i, word i ≠ []) :
    CircuitMarking (T.circuitGraph reads live) J where
  start j := ⟨j,⟨0,T.trace_length_pos nonempty j⟩⟩
  length j := (T.edges j).length
  closed j := by
    let _ : NeZero (T.edges j).length := ⟨(T.trace_length_pos nonempty j).ne'⟩
    change T.next^[(T.edges j).length] ⟨j,⟨0,T.trace_length_pos nonempty j⟩⟩ = _
    rw [T.next_inside,(rotate_closed _ _ _).mpr dvd_rfl]
  slots := Equiv.refl _
  slot_eq j p := by
    let _ : NeZero (T.edges j).length := ⟨(T.trace_length_pos nonempty j).ne'⟩
    change (⟨j,p⟩ : T.Visit) = T.next^[p.val] ⟨j,(0 : Fin (T.edges j).length)⟩
    rw [T.next_inside,rotate_iter]
    simp

theorem circuit_word (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i)) (nonempty : ∀ i, word i ≠ []) (j : J) :
    (T.circuitMarking reads live nonempty).word j = T.edges j := by
  let mark := T.circuitMarking reads live nonempty
  have read (i : Fin (T.edges j).length) :
      (T.circuitGraph reads live).dart ((T.circuitGraph reads live).next^[i.val] (mark.start j)) =
        (T.edges j).get i :=
    congrArg (T.circuitGraph reads live).dart (mark.slot_eq j i).symm
  change List.ofFn (fun i : Fin (T.edges j).length =>
    (T.circuitGraph reads live).dart ((T.circuitGraph reads live).next^[i.val] (mark.start j))) = _
  rw [funext read]
  exact List.ofFn_get _

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.circuit_word
