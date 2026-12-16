import WellNestedWordProblem.RelativeSurfaceMaps.PrescribedCoreLoops
import WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases

/-! The physical edge and Schreier sheet at each marked peripheral phase. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph

open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {V E : Type} {src dst : E → V}

/-- On a closed trace the last letter ends at the starting vertex of
the first letter. The same incidence relation holds at every position. -/
theorem closed_trace_step {v : V} {w : Word E} (loop : Trace src dst v w v)
    (q : Fin w.length) :
    initialEnd src dst (flip (w.get q)) = initialEnd src dst (w.get (finRotate _ q)) := by
  obtain ⟨m, _, tail⟩ := cut_trace loop q.val
  rw [List.drop_eq_getElem_cons q.isLt] at tail
  have rest := ((trace_cons ..).mp tail).2
  by_cases beforeEnd : q.val + 1 < w.length
  · rw [List.drop_eq_getElem_cons beforeEnd] at rest
    have joined := ((trace_cons ..).mp rest).1
    have rotated : (finRotate _ q).val = q.val + 1 := by
      rw [RepeatedPhases.rotate_val, Nat.mod_eq_of_lt beforeEnd]
    simpa only [List.get_eq_getElem, rotated] using joined
  · have last : q.val + 1 = w.length := by have := q.isLt; omega
    rw [List.drop_eq_nil_of_le last.ge] at rest
    have finish := nil_eq src dst rest
    have rotated : (finRotate _ q).val = 0 := by
      rw [RepeatedPhases.rotate_val, last, Nat.mod_self]
    have atStart : Trace src dst v (w.drop 0) v := loop
    rw [List.drop_eq_getElem_cons q.pos] at atStart
    have start := ((trace_cons ..).mp atStart).1
    simpa only [List.get_eq_getElem, rotated] using finish.trans start

end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets

noncomputable section

variable {I J A E : Type} {target : I → FreeGroup E} {rim : J → FreeGroup A}
variable (f : Hom target rim) (word : I → Word E) (M : CoreModel f.hom.range)

/-- Choose physical traces for the marked boundary loops, retaining their
original target phase and sheet. -/
structure PhaseTracks where
  base : J → M.V
  edges : J → Word M.E
  loop : ∀ j, Trace M.src M.dst (base j) (edges j) (base j)
  spelled : ∀ j, rename M.label (edges j) = WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.repeated (word (f.port j)) (f.degree j)
  placed : ∀ j, M.site (base j) = atSheet f.hom.range (f.turn j)

namespace PhaseTracks

def ofLoops (h : HasPrescribedCoreLoops f word M) : PhaseTracks f word M := by
  choose v placed path using h
  choose w trace spelled using path
  exact ⟨v, w, trace, spelled, placed⟩

variable {f word M} (P : PhaseTracks f word M)

theorem width (j : J) : (P.edges j).length =
    (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.repeated (word (f.port j)) (f.degree j)).length := by
  simpa only [rename, List.length_map] using congrArg List.length (P.spelled j)

def position (j : J) : Fin (f.degree j) × Fin (word (f.port j)).length ≃ Fin (P.edges j).length :=
  (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.position _ _).trans (finCongr (P.width j).symm)

theorem position_val (j : J) (n : Fin (f.degree j)) (k : Fin (word (f.port j)).length) :
    (P.position j (n,k)).val = n.val * (word (f.port j)).length + k.val :=
  WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.position_val _ _ n k

abbrev Visit := Σ j, Fin (P.edges j).length

def dart (s : P.Visit) : Lit M.E := (P.edges s.1).get s.2

def vertex (s : P.Visit) : M.V := initialEnd M.src M.dst (P.dart s)

def next : Equiv.Perm P.Visit := Equiv.sigmaCongrRight (fun j => finRotate (P.edges j).length)

def phase (s : P.Visit) : Tag word := ⟨f.port s.1, ((P.position s.1).symm s.2).2⟩

theorem step (s : P.Visit) :
    initialEnd M.src M.dst (flip (P.dart s)) = P.vertex (P.next s) :=
  closed_trace_step (P.loop s.1) s.2

theorem phase_next (s : P.Visit) : P.phase (P.next s) = cyclicNext word (P.phase s) := by
  change (⟨f.port s.1, ((P.position s.1).symm (finRotate _ s.2)).2⟩ : Tag word) =
    ⟨f.port s.1, finRotate _ ((P.position s.1).symm s.2).2⟩
  refine congrArg (Sigma.mk (f.port s.1)) (Fin.ext ?_)
  have phase_val (q : Fin (P.edges s.1).length) :
      ((P.position s.1).symm q).2.val = q.val % (word (f.port s.1)).length := rfl
  rw [phase_val (finRotate _ s.2), WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_val ((P.position s.1).symm s.2).2,
    phase_val s.2]
  apply WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_mod
  rw [P.width, WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.length]
  exact Nat.dvd_mul_left _ _

theorem dart_label (s : P.Visit) :
    (M.label (P.dart s).1, (P.dart s).2) = cyclicDir word (P.phase s) := by
  obtain ⟨j, q⟩ := s
  obtain ⟨⟨n, k⟩, rfl⟩ := (P.position j).surjective q
  have read := congrArg (fun p : Word E => p[(P.position j (n,k)).val]?) (P.spelled j)
  change ((P.edges j).map (fun a => (M.label a.1, a.2)))[(P.position j (n,k)).val]? = _ at read
  rw [List.getElem?_map, List.getElem?_eq_getElem (P.position j (n,k)).isLt] at read
  change some (M.label (P.dart ⟨j, P.position j (n,k)⟩).1, (P.dart ⟨j, P.position j (n,k)⟩).2) =
    (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.repeated (word (f.port j)) (f.degree j))[
      (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.position (word (f.port j)) (f.degree j) (n,k)).val]? at read
  rw [List.getElem?_eq_getElem (WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.position _ _ (n,k)).isLt] at read
  simpa only [← List.get_eq_getElem, WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.get_position,
    phase, Equiv.symm_apply_apply, cyclicDir] using Option.some.inj read

/-- The position reached after n whole laps and k letters is read with
the original right coset representative and exactly the marked prefix. -/
theorem site_at (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (j : J) (n : Fin (f.degree j)) (k : Fin (word (f.port j)).length) :
    M.site (P.vertex ⟨j, P.position j (n,k)⟩) =
      atSheet f.hom.range (f.turn j * target (f.port j) ^ (n.val : ℤ) *
        FreeGroup.mk ((word (f.port j)).take k.val)) := by
  let q := P.position j (n,k)
  obtain ⟨m, front, back⟩ := cut_trace (P.loop j) q.val
  rw [List.drop_eq_getElem_cons q.isLt] at back
  have location : m = P.vertex ⟨j,q⟩ := ((trace_cons ..).mp back).1
  let seats : Seats f.hom.range M.src M.dst M.label := ⟨M.site, M.injective, M.edge⟩
  have read := seats.read front
  change advance f.hom.range (FreeGroup.mk (rename M.label ((P.edges j).take q.val)))
    (M.site (P.base j)) = M.site m at read
  have prefixEq : rename M.label ((P.edges j).take q.val) =
      WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.repeated (word (f.port j)) n.val ++ (word (f.port j)).take k.val := by
    change ((P.edges j).take q.val).map (fun a => (M.label a.1,a.2)) = _
    rw [List.map_take]
    change (rename M.label (P.edges j)).take q.val = _
    rw [P.spelled]
    exact WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.take_position _ n k
  rw [prefixEq, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, reads, P.placed, advance_at, location] at read
  simpa only [mul_assoc, zpow_natCast] using read.symm

end PhaseTracks

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.closed_trace_step
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.phase_next
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.dart_label
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.site_at
