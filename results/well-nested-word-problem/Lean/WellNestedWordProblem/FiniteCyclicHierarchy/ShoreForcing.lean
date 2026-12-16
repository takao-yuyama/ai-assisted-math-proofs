import WellNestedWordProblem.FiniteCyclicHierarchy.TreeSides

/-! Orientations pointing across a fixed tree edge agree in its source
shore on the direction toward that edge. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

open SimpleGraph
variable {V : Type} {X : SimpleGraph V}

private theorem reverse_along_path (A : TreeOrientation X) {x z o : V}
    (p : X.Walk x z) (simple : p.IsPath) (away : o ∉ p.support)
    (arrow : A.forward x o) : ∀ e ∈ p.darts, A.forward e.snd e.fst := by
  induction p generalizing o with
  | nil => simp
  | @cons x y z edge p ih =>
    have no : ¬ A.forward x y := by
      intro f
      have e : o = y := A.single arrow f
      apply away
      rw [e, Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support
    have backward : A.forward y x := (A.opposite edge.symm).mpr no
    have tail := (Walk.cons_isPath_iff edge p).mp simple
    intro e mem
    rw [Walk.darts_cons, List.mem_cons] at mem
    rcases mem with rfl | later
    · exact backward
    · exact ih tail.1 tail.2 backward _ later

theorem forced_direction (tree : X.IsTree) (e : X.Dart) (m : V) (left : shore e m) :
    ∃ n, ∀ A : TreeOrientation X, A.forward e.fst e.snd → A.forward m n := by
  classical
  by_cases same : m = e.fst
  · exact ⟨e.snd, fun A arrow => same.symm ▸ arrow⟩
  · obtain ⟨p, hp⟩ := left.exists_isPath
    let Y := X.deleteEdges {e.edge}
    have outside : e.snd ∉ p.support := by
      intro hit
      exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic e.adj))
        (p.takeUntil _ hit).reachable
    have keep {edge : Sym2 V} (h : edge ∈ p.edges) : edge ∈ X.edgeSet :=
      edgeSet_mono (deleteEdges_le _) (p.edges_subset_edgeSet h)
    let q := p.transfer X (fun _ h => keep h)
    have hq : q.IsPath := hp.transfer _
    have away : e.snd ∉ q.support := by simpa [q] using outside
    have existsLast : ¬ q.Nil := Walk.not_nil_of_ne (Ne.symm same)
    let d := q.lastDart existsLast
    exact ⟨d.fst, fun A arrow =>
      reverse_along_path A q hq away arrow d (q.lastDart_mem_darts existsLast)⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation.forced_direction
