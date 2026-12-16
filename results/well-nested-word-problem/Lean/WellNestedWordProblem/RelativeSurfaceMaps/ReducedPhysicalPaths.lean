import WellNestedWordProblem.RelativeSurfaceMaps.FoldedLoopReduction
import WNGraphPairRayPrefixes

/-! Reduced words in the physical edge alphabet represent actual
paths, with unique endpoints and the usual prefix operations. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {V X : Type} (src dst : X → V)

theorem trace_append_iff {u v : V} (p q : Word X) :
    Trace src dst u (p ++ q) v ↔ ∃ x, Trace src dst u p x ∧ Trace src dst x q v := by
  refine ⟨?_,fun ⟨_,start,tail⟩ => append_trace src dst start tail⟩
  induction p generalizing u with
  | nil => exact fun h => ⟨u,.nil _,h⟩
  | cons a p ih =>
    intro h
    obtain ⟨site,next⟩ := (trace_cons src dst a (p ++ q) u v).mp h
    obtain ⟨x,first,last⟩ := ih next
    exact ⟨x,(trace_cons src dst a p u x).mpr ⟨site,first⟩,last⟩

theorem trace_end_unique {u v z : V} {p : Word X}
    (first : Trace src dst u p v) (second : Trace src dst u p z) : v = z := by
  induction p generalizing u with
  | nil => exact (nil_eq src dst first).symm.trans (nil_eq src dst second)
  | cons a p ih =>
    exact ih ((trace_cons src dst a p _ _).mp first).2 ((trace_cons src dst a p _ _).mp second).2

private theorem rename_id_word (p : Word X) : rename id p = p := by
  have eq : (fun d : Lit X => (id d.1,d.2)) = id := funext Prod.eta
  simp only [rename,eq,List.map_id]

/-- Reducing a path word in the physical alphabet preserves both endpoints. -/
theorem trace_toWord [DecidableEq X] {u v : V} {p : Word X}
    (h : Trace src dst u p v) : Trace src dst u (FreeGroup.mk p).toWord v := by
  have folded : Folded src dst (id : X → X) :=
    ⟨fun _ _ equal _ => equal,fun _ _ equal _ => equal⟩
  have route : Route src dst id u v p := ⟨p,h,rename_id_word p⟩
  obtain ⟨q,walk,reads⟩ := reduced_route src dst id folded route FreeGroup.reduce.red
  rw [rename_id_word] at reads
  simpa only [FreeGroup.toWord_mk,← reads] using walk

theorem trace_last_end {u v : V} {p : Word X} {a : Lit X}
    (h : Trace src dst u p v) (last : p.getLast? = some a) :
    initialEnd src dst (flip a) = v := by
  have nonempty : p ≠ [] := by intro eq; simp [eq] at last
  have eq : p.dropLast ++ [a] = p := by
    have ha : p.getLast nonempty = a := Option.some.inj
      ((List.getLast?_eq_getLast_of_ne_nil nonempty).symm.trans last)
    rw [← ha,List.dropLast_append_getLast]
  obtain ⟨x,_,tail⟩ := (trace_append_iff src dst _ _).mp (eq.symm ▸ h)
  exact nil_eq src dst ((trace_cons src dst a [] x v).mp tail).2

/-- At the join of two reduced words, the last dart and the first
dart must not be inverses. -/
theorem reduced_append_iff (p q : Word X) :
    FreeGroup.IsReduced (p ++ q) ↔
      FreeGroup.IsReduced p ∧ FreeGroup.IsReduced q ∧
        ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, flip a ≠ b := by
  simp only [FreeGroup.IsReduced,List.isChain_append]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  rcases a with ⟨x,s⟩
  rcases b with ⟨y,t⟩
  cases s <;> cases t <;> simp [WellNestedWordProblem.SurfaceGraph.Polygon.flip]

theorem norm_of_reduced [DecidableEq X] {p : Word X} (h : FreeGroup.IsReduced p) :
    FreeGroup.norm (FreeGroup.mk p) = p.length := by
  rw [FreeGroup.norm,FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp h]

theorem inverted_eq_invRev (p : Word X) : inverted p = FreeGroup.invRev p := by
  have sides : (WellNestedWordProblem.SurfaceGraph.Polygon.flip : Lit X → Lit X) = fun a => (a.1,!a.2) := by
    funext a
    rcases a with ⟨e,b⟩
    rfl
  simp only [inverted,FreeGroup.invRev,List.map_reverse,sides]

theorem reduced_inverted [DecidableEq X] {p : Word X} (h : FreeGroup.IsReduced p) :
    FreeGroup.IsReduced (inverted p) := by
  rw [inverted_eq_invRev,FreeGroup.isReduced_iff_reduce_eq,FreeGroup.reduce_invRev,
    FreeGroup.isReduced_iff_reduce_eq.mp h]

end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.trace_toWord
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.reduced_append_iff
