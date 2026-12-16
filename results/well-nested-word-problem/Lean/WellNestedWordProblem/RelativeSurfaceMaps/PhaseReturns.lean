import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralLabelPaths
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedMarkings
import WNSurfaceGraphPointedRows
import WNSurfaceGraphReturnPaths

/-! Return maps on the visits above position zero of a peripheral word. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Ribbon

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

theorem phase_iterate (s : G.Visit) (n : ℕ) :
    G.phase (G.next^[n] s) = (cyclicNext w)^[n] (G.phase s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',G.phase_next,ih]

theorem phase_pow (s : G.Visit) (n : ℕ) :
    G.phase ((G.next ^ n) s) = ((cyclicNext w) ^ n) (G.phase s) := by
  simpa only [← G.next.iterate_eq_pow,← (cyclicNext w).iterate_eq_pow] using G.phase_iterate s n

abbrev AtPhase (t : Tag w) := {s : G.Visit // G.phase s = t}

instance instFiniteAtPhase (t : Tag w) : Finite (G.AtPhase t) :=
  Finite.of_injective (fun s : G.AtPhase t => G.vertex s.val)
    (fun a b site => Subtype.ext (G.separated site (a.property.trans b.property.symm)))

/-- Moving a prescribed number of positions is a bijection between
the two corresponding phase fibres of the actual visit permutation. -/
def advance (n : ℕ) (t u : Tag w) (phase : ((cyclicNext w) ^ n) t = u) :
    G.AtPhase t ≃ G.AtPhase u :=
  (G.next ^ n).subtypeEquiv (fun s => by
    constructor
    · intro h
      exact (G.phase_pow s n).trans
        ((congrArg (fun r => ((cyclicNext w) ^ n) r) h).trans phase)
    · intro h
      exact ((cyclicNext w) ^ n).injective ((G.phase_pow s n).symm.trans (h.trans phase.symm)))

variable (i : I) (positive : 0 < (w i).length)

abbrev FirstVisits := G.AtPhase (firstTag w i positive)

/-- The permutation obtained by one complete lap of the target circle. -/
noncomputable def lap : Equiv.Perm (G.FirstVisits i positive) :=
  WellNestedWordProblem.SurfaceGraph.Ribbon.lap G.next (cyclicNext w) G.phase G.phase_next
    (firstTag w i positive) (w i).length (row_closes w i positive)

theorem lap_val (s : G.FirstVisits i positive) :
    (G.lap i positive s).val = G.next^[(w i).length] s.val :=
  WellNestedWordProblem.SurfaceGraph.Ribbon.lap_val G.next (cyclicNext w) G.phase G.phase_next
    (firstTag w i positive) (w i).length (row_closes w i positive) s

theorem lap_pow_val (n : ℕ) (s : G.FirstVisits i positive) :
    (((G.lap i positive) ^ n) s).val = G.next^[n * (w i).length] s.val := by
  rw [← (G.lap i positive).iterate_eq_pow, Nat.mul_comm n]
  exact WellNestedWordProblem.SurfaceGraph.Ribbon.lap_power G.next (cyclicNext w) G.phase G.phase_next
    (firstTag w i positive) (w i).length (row_closes w i positive) n s

theorem first_advance_tag (q : Fin (w i).length) :
    (cyclicNext w)^[q.val] (firstTag w i positive) = ⟨i,q⟩ := by
  let _ : NeZero (w i).length := ⟨positive.ne'⟩
  change (cyclicNext w)^[q.val] ⟨i,(0 : Fin (w i).length)⟩ = _
  rw [row_shift,rotate_iter]
  simp

/-- A lap started above the first position spells the original word
as a literal list of labels. -/
theorem lap_word (s : G.FirstVisits i positive) :
    rename G.label (G.visitWord s.val (w i).length) = w i := by
  calc
    _ = List.ofFn (fun q : Fin (w i).length => G.dartLabel (G.dart (G.next^[q.val] s.val))) := by
      rw [rename,visitWord,List.map_ofFn]
      rfl
    _ = List.ofFn (w i).get := by
      congr 1
      funext q
      have phase : G.phase (G.next^[q.val] s.val) = ⟨i,q⟩ := by
        rw [G.phase_iterate,s.property]
        exact first_advance_tag i positive q
      exact (G.dart_label _).trans (congrArg (cyclicDir w) phase)
    _ = _ := List.ofFn_get _

theorem lap_path (s : G.FirstVisits i positive) :
    FreeGroup.mk (w i) ∈ PathValues G.src G.dst G.label
      (G.vertex s.val) (G.vertex (G.lap i positive s).val) := by
  refine ⟨G.visitWord s.val (w i).length,?_,?_⟩
  · rw [G.lap_val]
    exact G.visit_path s.val (w i).length
  · exact (G.readLabel_eq_mk _).trans (congrArg FreeGroup.mk (G.lap_word i positive s))

theorem lap_path_pow (n : ℕ) (s : G.FirstVisits i positive) :
    FreeGroup.mk (w i) ^ n ∈ PathValues G.src G.dst G.label
      (G.vertex s.val) (G.vertex (((G.lap i positive) ^ n) s).val) := by
  induction n generalizing s with
  | zero =>
    simpa only [pow_zero,Equiv.Perm.one_apply] using empty_path G.src G.dst G.label (G.vertex s.val)
  | succ n ih =>
    have endpoint : (((G.lap i positive) ^ (n+1)) s).val =
        (((G.lap i positive) ^ n) (G.lap i positive s)).val :=
      congrArg (fun r : Equiv.Perm (G.FirstVisits i positive) => (r s).val)
        (pow_succ (G.lap i positive) n)
    rw [endpoint,pow_succ' (FreeGroup.mk (w i)) n]
    exact product_paths G.src G.dst G.label (G.lap_path i positive s) (ih (G.lap i positive s))

/-- The power of the word for an arbitrary integer number of laps
is read by an actual path, traversed backwards for a negative power. -/
theorem lap_path_zpow (n : ℤ) (s : G.FirstVisits i positive) :
    FreeGroup.mk (w i) ^ n ∈ PathValues G.src G.dst G.label
      (G.vertex s.val) (G.vertex (((G.lap i positive) ^ n) s).val) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using G.lap_path_pow i positive n s
  | negSucc n =>
    let q := ((G.lap i positive) ^ (Int.negSucc n : ℤ)) s
    have back : ((G.lap i positive) ^ (n+1)) q = s := by
      change ((G.lap i positive) ^ (n+1)) (((G.lap i positive) ^ (Int.negSucc n : ℤ)) s) = s
      rw [zpow_negSucc]
      exact Equiv.apply_symm_apply _ _
    have path := G.lap_path_pow i positive (n+1) q
    rw [back] at path
    change FreeGroup.mk (w i) ^ (Int.negSucc n : ℤ) ∈ PathValues G.src G.dst G.label
      (G.vertex s.val) (G.vertex q.val)
    rw [zpow_negSucc]
    exact invert_path G.src G.dst G.label path

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.advance
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.lap_pow_val
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.lap_word
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.lap_path_zpow
