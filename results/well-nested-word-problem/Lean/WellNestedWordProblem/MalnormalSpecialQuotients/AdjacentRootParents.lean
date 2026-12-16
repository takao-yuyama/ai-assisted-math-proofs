import WNPlaneRootedTreeAction

/-! Moving the root across a single edge changes the predecessor
only at the two endpoints of that edge. -/
namespace WNPlane.TreeAction

open SimpleGraph

variable {V : Type} {X : SimpleGraph V}

theorem parent_for_adjacent_root (tree : X.IsTree) {u v : V} (e : X.Adj u v) :
    parent tree u v=u := by
  have near := parent_spec tree u v (fun h => e.ne h.symm)
  have len : X.dist u v=1 := by
    have down := tree.dist_eq_dist_add_one_of_adj u e
    rw [X.dist_self] at down
    omega
  have eq : X.dist u u+1=X.dist u v := by rw [X.dist_self,len]
  exact down_unique tree u v _ u near.1 e.symm near.2 eq

private theorem same_downward_step_if_root_is_nearer (tree : X.IsTree) {u v x : V}
    (e : X.Adj u v) (xu : x≠u) (xv : x≠v) (dist : X.dist u x+1=X.dist v x) :
    parent tree u x=parent tree v x := by
  let q := parent tree u x
  have step := parent_spec tree u x xu
  have second := parent_spec tree v x xv
  have unit : X.dist v u=1 := by
    have close := tree.dist_eq_dist_add_one_of_adj v e.symm
    rw [X.dist_self] at close
    omega
  have high : X.dist v q≤X.dist v u+X.dist u q := tree.connected.dist_triangle
  rw [unit] at high
  have drop : X.dist u q+1=X.dist u x := step.2
  have levels : X.dist v x=X.dist v q+1 ∨ X.dist v q=X.dist v x+1 :=
    tree.dist_eq_dist_add_one_of_adj v step.1
  have needed : X.dist v q+1=X.dist v x := by rcases levels with a|a <;> omega
  exact down_unique tree v x _ _ step.1 second.1 needed second.2

theorem parent_away_from_adjacent_roots (tree : X.IsTree) {u v x : V}
    (e : X.Adj u v) (xu : x≠u) (xv : x≠v) : parent tree u x=parent tree v x := by
  have alt := tree.dist_eq_dist_add_one_of_adj x e
  rw [X.dist_comm (u:=x) (v:=u),X.dist_comm (u:=x) (v:=v)] at alt
  rcases alt with h|h
  · exact (same_downward_step_if_root_is_nearer tree e.symm xv xu h.symm).symm
  · exact same_downward_step_if_root_is_nearer tree e xu xv h.symm

theorem graph_iso_preserves_dist (conn : X.Connected) (f : X≃g X) (x y : V) :
    X.dist (f x) (f y)=X.dist x y := by
  have smaller (g : X≃g X) (u v : V) : X.dist (g u) (g v)≤X.dist u v := by
    obtain ⟨p,read⟩ := conn.exists_walk_length_eq_dist u v
    exact (X.dist_le (p.map g.toHom)).trans_eq ((Walk.length_map ..).trans read)
  refine Nat.le_antisymm (smaller f x y) ?_
  simpa only [f.symm_apply_apply] using smaller f.symm (f x) (f y)

theorem parent_commutes_with_graph_iso (tree : X.IsTree) (f : X≃g X) {o x : V}
    (other : x≠o) : f (parent tree o x)=parent tree (f o) (f x) := by
  have first := parent_spec tree o x other
  have second := parent_spec tree (f o) (f x) (fun h => other (f.injective h))
  refine down_unique tree (f o) (f x) _ _ (f.toHom.map_adj first.1) second.1 ?_ second.2
  rw [graph_iso_preserves_dist tree.connected f,graph_iso_preserves_dist tree.connected f]
  exact first.2

end WNPlane.TreeAction

#print axioms WNPlane.TreeAction.parent_away_from_adjacent_roots

#print axioms WNPlane.TreeAction.parent_commutes_with_graph_iso
