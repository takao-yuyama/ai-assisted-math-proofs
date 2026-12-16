import WellNestedWordProblem.RelativeSurfaceMaps.CoreBridgeSides
import WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead
variable {E V I:Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype I] {src dst:E→V}
omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem constant_on_tree {Y:Type} (t:Choice src dst) (f:V→Y) (equal:∀e,f (src e)=f (dst e)) (v:V):
    f v=f t.tree.root:=by
  by_cases base:v=t.tree.root
  · rw [base]
  · have ih:=constant_on_tree t f equal (t.tree.parent v)
    have edge:=equal (t.bond v base)
    rcases t.joins v base with ⟨l,r⟩|⟨l,r⟩ <;>rw [l,r] at edge
    · exact edge.symm.trans ih
    · exact edge.trans ih
termination_by t.tree.height v
decreasing_by have:=t.tree.lower v base;omega

theorem all_twice_at (base:Choice src dst) (rank:2≤Nat.card (NonTree base)) (leafless:∀v,2≤degree src dst v)
    (w:I→Word E) (v:I→V) (paths:∀i,Trace src dst (v i) (w i) (v i))
    (unsplit:∀t:Choice src dst,t.tree.root=base.tree.root→¬HasFreeSplitting (fun i=>contract t (w i))) (e:E):
    2≤∑i,use e (w i):=by
  classical
  let Kept:={f:E // f≠e}
  let s (j:Kept):=src j.val
  let d (j:Kept):=dst j.val
  let X:=links s d
  by_cases connected:X.Preconnected
  · obtain ⟨r,root⟩:=GraphRoutes.spanning s d base.tree.root connected
    let t:Choice src dst:={tree:=r.tree,bond:=fun x ne=>(r.bond x ne).val,joins:=r.joins}
    have avoids:¬inTree t e:=by rintro ⟨x,h,eq⟩;exact (r.bond x h).property eq
    have same:Nat.card (NonTree t)=Nat.card (NonTree base):=by
      have a:=euler t;have b:=euler base
      change Nat.card (NonTree t)+_= _ at a
      change Nat.card (NonTree base)+_= _ at b
      omega
    let _ :Nontrivial (NonTree t):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [←Nat.card_eq_fintype_card,same];omega)
    exact chord_twice t w (unsplit t root) ⟨e,avoids⟩
  · let color (v:V):Bool:=decide (X.Reachable (src e) v)
    have other (f:E) (ne:f≠e):color (src f)=color (dst f):=by
      have edge:X.Reachable (src f) (dst f):=by
        by_cases h:src f=dst f
        · rw [h]
        · exact (show X.Adj _ _ from ⟨h,⟨f,ne⟩,Or.inl ⟨rfl,rfl⟩⟩).reachable
      have iff_:X.Reachable (src e) (src f)↔X.Reachable (src e) (dst f):=⟨fun p=>p.trans edge,fun p=>p.trans edge.symm⟩
      simp only [color,propext iff_]
    have crosses:color (src e)≠color (dst e):=by
      intro eq
      have every (f:E):color (src f)=color (dst f):=by by_cases h:f=e;exact h ▸ eq;exact other f h
      have hit (z:V):X.Reachable (src e) z:=by
        have atSrc:color (src e)=true:=by simp [color]
        have a:=constant_on_tree base color every z
        have b:=constant_on_tree base color every (src e)
        exact of_decide_eq_true (a.trans (b.symm.trans atSrc))
      exact connected (fun u j=>(hit u).symm.trans (hit j))
    exact separating_twice base leafless w v paths (unsplit base rfl) e color crosses other
theorem all_twice (base:Choice src dst) (rank:2≤Nat.card (NonTree base)) (leafless:∀v,2≤degree src dst v)
    (w:I→Word E) (v:I→V) (paths:∀i,Trace src dst (v i) (w i) (v i))
    (unsplit:∀t:Choice src dst,¬HasFreeSplitting (fun i=>contract t (w i))) (e:E):
    2≤∑i,use e (w i):=all_twice_at base rank leafless w v paths (fun t _=>unsplit t) e
#print axioms all_twice
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
