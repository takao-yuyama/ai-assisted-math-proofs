import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalPathColors

/-! Contracting a spanning tree does not create cancellation in the
literal word of a nonbacktracking physical path. -/

namespace WellNestedWordProblem.SurfaceGraph.Spanning

open WellNestedWordProblem.SurfaceGraph.Polygon
variable {V X : Type} {src dst : X → V} (t : Choice src dst)

/-- A word using just the chosen tree has empty contracted word. -/
theorem contract_tree_letters (p : Word X)
    (tree : ∀ a ∈ p, inTree t a.1) : contract t p = [] := by
  classical
  induction p with
  | nil => rfl
  | cons a p ih =>
    have inTree := tree a (List.mem_cons_self ..)
    have tail := ih (fun b hb => tree b (List.mem_cons_of_mem a hb))
    change save t a ++ contract t p = []
    simp only [save,dite_eq_left inTree,List.nil_append,tail]

/-- The first literal retained by contraction is preceded only by
tree edges in the physical word. -/
theorem contract_head_origin {p : Word X} {a : Lit (NonTree t)}
    (head : (contract t p).head? = some a) :
    ∃ l r, p = l ++ originalEdge t a :: r ∧ ∀ d ∈ l, inTree t d.1 := by
  classical
  induction p with
  | nil => cases head
  | cons d p ih =>
    change (save t d ++ contract t p).head? = _ at head
    by_cases inside : inTree t d.1
    · simp only [save,dite_eq_left inside,List.nil_append] at head
      obtain ⟨l,r,spell,tree⟩ := ih head
      exact ⟨d::l,r,congrArg (List.cons d) spell,fun e h => (List.mem_cons.mp h).elim
        (fun eq => eq.symm ▸ inside) (tree e)⟩
    · have seen : (⟨d.1,inside⟩,d.2) = a := by
        simpa only [save,dite_eq_right inside,List.singleton_append,List.head?_cons,Option.some.injEq] using head
      exact ⟨[],p,by exact congrArg (fun b => originalEdge t b :: p) seen,by simp⟩

end WellNestedWordProblem.SurfaceGraph.Spanning

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : WellNestedWordProblem.GraphPair.Whitehead.Multiword I E}
variable (G : PeripheralGraph w) (t : Choice G.src G.dst)

/-- An apparent adjacent inverse pair after contraction would bound
a reduced, closed path in the spanning tree. Such a path is empty
and would already have been a backtrack. -/
theorem trace_contract_reduced {u v : G.V} {p : Word G.E'}
    (walk : Trace G.src G.dst u p v) :
    FreeGroup.IsReduced p → FreeGroup.IsReduced (contract t p) := by
  classical
  induction walk with
  | nil u => simp [FreeGroup.IsReduced,contract]
  | cons a rest v walk ih =>
    intro reduced
    have physical := (reduced_append_iff [a] rest).mp reduced
    have last := ih physical.2.1
    change FreeGroup.IsReduced (save t a ++ contract t rest)
    by_cases used : inTree t a.1
    · simpa only [save,dite_eq_left used,List.nil_append] using last
    let first : Lit (NonTree t) := (⟨a.1,used⟩,a.2)
    have eqSave : save t a = [first] := by simp only [save,dite_eq_right used,first]
    rw [eqSave]
    apply (reduced_append_iff _ _).mpr
    refine ⟨by simp [FreeGroup.IsReduced],last,?_⟩
    intro d hd e he inverse
    have ed : first = d := by simpa using hd
    subst d
    have head : (contract t rest).head? = some e := Option.mem_def.mp he
    obtain ⟨before,after,parts,tree⟩ := contract_head_origin t head
    let b := originalEdge t e
    have flipEq : flip a = b := congrArg (originalEdge t) inverse
    have route : Trace G.src G.dst (initialEnd G.src G.dst (flip a)) (before ++ b :: after) v :=
      parts ▸ walk
    obtain ⟨q,tail,more⟩ := (trace_append_iff G.src G.dst _ _).mp route
    have at_ : q = initialEnd G.src G.dst (flip a) :=
      ((trace_cons G.src G.dst b after q v).mp more).1.trans
        (congrArg (initialEnd G.src G.dst) flipEq.symm)
    have closed : Trace G.src G.dst (initialEnd G.src G.dst (flip a)) before
        (initialEnd G.src G.dst (flip a)) := at_ ▸ tail
    have erased : contractHom t (FreeGroup.mk before) = 1 := by
      rw [contractHom_read,contract_tree_letters t before tree]
      rfl
    have dead : FreeGroup.mk before = 1 := by
      by_contra nontrivial
      exact G.contract_loop_ne_one t closed nontrivial erased
    have short := norm_of_reduced ((reduced_append_iff before (b::after)).mp (parts ▸ physical.2.1)).1
    rw [dead,FreeGroup.norm_one] at short
    have empty := List.length_eq_zero_iff.mp short.symm
    exact physical.2.2 a (by simp) b (by simp [parts,empty,b]) flipEq

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.trace_contract_reduced
