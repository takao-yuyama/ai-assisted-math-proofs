import WNSurfaceGraphTreeGauges
namespace WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E L H:Type} [Group L] [Group H] {src dst:E→V} (t:Choice src dst)

theorem gauge_root (a:E→L) : gauge t a t.tree.root=1 := by rw [gauge.eq_1]; simp

theorem uniquely (a:E→L) (p:V→L) (root:p t.tree.root=1)
    (edges:∀e,inTree t e→p (src e)*a e=p (dst e)) (v:V) : gauge t a v=p v := by
  by_cases h:v=t.tree.root
  · subst v; rw [gauge_root,root]
  · have prev := uniquely a p root edges (t.tree.parent v)
    let e:=t.bond v h
    have isTree:inTree t e := ⟨v,h,rfl⟩
    have first:=gauge_bond t a e isTree
    have second:=edges e isTree
    rcases t.joins v h with d|d
    · change src e=t.tree.parent v ∧ dst e=v at d
      rw [d.1,d.2,prev] at first; rw [d.1,d.2] at second
      exact first.symm.trans second
    · change src e=v ∧ dst e=t.tree.parent v at d
      rw [d.1,d.2,prev] at first; rw [d.1,d.2] at second
      exact mul_right_cancel (first.trans second.symm)
termination_by t.tree.height v
decreasing_by have low:=t.tree.lower v h; omega

theorem gauge_map (a:E→L) (f:L→*H) (v:V) : gauge t (f∘a) v=f (gauge t a v) := by
  apply uniquely t (f∘a) (fun q=>f (gauge t a q))
  · rw [gauge_root,map_one]
  · intro e he; simpa using congrArg f (gauge_bond t a e he)

end WellNestedWordProblem.SurfaceGraph.Spanning
