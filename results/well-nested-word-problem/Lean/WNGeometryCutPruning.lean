import WNPlaneRootedTreeAction
import WNBassPrunedTerminal
import WNBassAlternatives

/-! If nontrivial edge stabilizers occur only at terminal vertices,
the subtree of nonterminal vertices has trivial edge stabilizers.
Bass--Serre theory then gives a free decomposition or an infinite cyclic group. -/
namespace WNPlane.TreeAction

open MullerSchupp.GroupTree WellNestedWordProblem.ResidualFreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {D : Rooted V} (A : Action G V D)

private theorem nonterminal_nonempty (no : NoInversion A) (moves : ∀ v, ∃ g, A.act g v ≠ v) :
    {v | ¬ WellNestedWordProblem.BassSerre.Pruning.Terminal D v}.Nonempty := by
  classical
  by_contra empty
  have all (v : V) : WellNestedWordProblem.BassSerre.Pruning.Terminal D v := by
    by_contra h
    exact empty ⟨v, h⟩
  let o := D.root
  have next (v : V) (ne : v ≠ o) : D.Adj o v := by
    have parent := WellNestedWordProblem.BassSerre.Pruning.parent_out (∅ : Set V) (fun v _ => all v) ne (by simp)
    exact Or.inr ⟨ne, parent⟩
  obtain ⟨g, moved⟩ := moves o
  let q := A.act g o
  have link := next q moved
  have return_ : A.act g q = o := by
    by_contra e
    have same := all o _ _ (next _ e) link
    have pre := congrArg (A.act g⁻¹) same
    change A.act g⁻¹ (A.act g q) = A.act g⁻¹ (A.act g o) at pre
    rw [WellNestedWordProblem.BassSerre.Pruning.cancel_act, WellNestedWordProblem.BassSerre.Pruning.cancel_act] at pre
    exact moved pre
  exact no g _ _ link rfl return_

theorem pruned_of_terminal_fixed_edges (no : NoInversion A) (moves : ∀ v, ∃ g, A.act g v ≠ v)
    (terminal : ∀ (g : G) (u v : V), D.Adj u v → g ≠ 1 → A.act g u = u → A.act g v = v →
      WellNestedWordProblem.BassSerre.Pruning.Terminal D u ∨ WellNestedWordProblem.BassSerre.Pruning.Terminal D v) :
    ∃ (U : Type) (t : Rooted U) (a : Action G U t),
      NoInversion a ∧ WellNestedWordProblem.BassSerre.EdgeFree a ∧ ∀ v, ∃ g, a.act g v ≠ v := by
  let keep := {v | ¬ WellNestedWordProblem.BassSerre.Pruning.Terminal D v}
  have occupied : keep.Nonempty := nonterminal_nonempty A no moves
  have discard (v : V) (out : v ∉ keep) : WellNestedWordProblem.BassSerre.Pruning.Terminal D v :=
    Classical.byContradiction out
  have stable : WellNestedWordProblem.BassSerre.Pruning.Stable A keep := by
    intro g v survives h
    exact survives ((WellNestedWordProblem.BassSerre.Pruning.terminal_move A g v).mp h)
  let pruned := WellNestedWordProblem.BassSerre.Pruning.action A keep occupied discard stable
  have retained := WellNestedWordProblem.BassSerre.Pruning.no_flip A keep occupied discard stable no
  have free : WellNestedWordProblem.BassSerre.EdgeFree pruned := by
    intro g e fixes
    by_contra non
    have adj := (WellNestedWordProblem.BassSerre.Pruning.adj keep occupied discard e.src e.dst).mp e.edge
    have hu : A.act g e.src.val = e.src.val := congrArg (fun f => f.src.val) fixes
    have hv : A.act g e.dst.val = e.dst.val := congrArg (fun f => f.dst.val) fixes
    exact (terminal g _ _ adj non hu hv).elim e.src.property e.dst.property
  refine ⟨keep, _, pruned, retained, free, fun v => ?_⟩
  obtain ⟨g, moved⟩ := moves v.val
  exact ⟨g, fun h => moved (congrArg Subtype.val h)⟩

theorem pruned_of_graph_action {X : SimpleGraph V} (tree : X.IsTree) (o : V)
    (B : MulAction G V) (pres : ∀ g u v, X.Adj u v → X.Adj (B.smul g u) (B.smul g v))
    (no : ∀ g u v, X.Adj u v → B.smul g u = v → B.smul g v = u → False)
    (moves : ∀ v, ∃ g, B.smul g v ≠ v)
    (terminal : ∀ (g : G) (u v : V), X.Adj u v → g ≠ 1 → B.smul g u = u → B.smul g v = v →
      (∀ w, X.Adj u w → w = v) ∨ (∀ w, X.Adj v w → w = u)) :
    ∃ (U : Type) (t : Rooted U) (a : Action G U t),
      NoInversion a ∧ WellNestedWordProblem.BassSerre.EdgeFree a ∧ ∀ v, ∃ g, a.act g v ≠ v := by
  let _ := B
  let act := action tree o (fun g {_ _} e => pres g _ _ e)
  have inv : NoInversion act := fun g u v e => no g u v ((adjacency tree o u v).mp e)
  refine pruned_of_terminal_fixed_edges act inv moves (fun g u v adj non hu hv => ?_)
  rcases terminal g u v ((adjacency tree o u v).mp adj) non hu hv with left | right
  · exact Or.inl (fun x y ex ey => (left x ((adjacency tree o u x).mp ex)).trans (left y ((adjacency tree o u y).mp ey)).symm)
  · exact Or.inr (fun x y ex ey => (right x ((adjacency tree o v x).mp ex)).trans (right y ((adjacency tree o v y).mp ey)).symm)

theorem splitting_of_graph_action_after_pruning {X : SimpleGraph V} (tree : X.IsTree) (o : V)
    (B : MulAction G V) (pres : ∀ g u v, X.Adj u v → X.Adj (B.smul g u) (B.smul g v))
    (no : ∀ g u v, X.Adj u v → B.smul g u = v → B.smul g v = u → False)
    (moves : ∀ v, ∃ g, B.smul g v ≠ v)
    (terminal : ∀ (g : G) (u v : V), X.Adj u v → g ≠ 1 → B.smul g u = u → B.smul g v = v →
      (∀ w, X.Adj u w → w = v) ∨ (∀ w, X.Adj v w → w = u)) :
    (∃ d : Factorization G, 1 < Fintype.card d.I) ∨ Nonempty (Multiplicative ℤ ≃* G) := by
  obtain ⟨_, _, a, inv, free, moves⟩ := pruned_of_graph_action tree o B pres no moves terminal
  exact WellNestedWordProblem.BassSerre.split_or_cyclic inv free (fun v fixed => by
    obtain ⟨g, moved⟩ := moves v
    exact moved (fixed g))

#print axioms pruned_of_terminal_fixed_edges
#print axioms pruned_of_graph_action
#print axioms splitting_of_graph_action_after_pruning

end WNPlane.TreeAction
