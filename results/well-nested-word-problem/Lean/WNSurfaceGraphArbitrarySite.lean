import WNSurfaceGraphFramedSurface
import WNBassReroot
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceMCFG Cayley MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls)
variable (f:∀i,X i→H) (r L R:E→H)
variable (leftWord:∀e,value (f (D.src e)) (D.front e)=L e*r e*(L e)⁻¹)
variable (rightWord:∀e,value (f (D.dst e)) (D.back e)=R e*(r e)⁻¹*(R e)⁻¹)
variable (a:Action H U t) (site:I→U) (mid:E→U)

include no all leftWord rightWord in
theorem surface_at [Fintype E] [Finite (Vert X)] (oneEdge:E) (quad:Quadratic (vertexWords D ls))
    (live:∀e,¬IsOfFinOrder (r e)) (faithful:Function.Injective (FreeGroup.lift (f D.tree.tree.root)))
    (fixed:∀i (x:FreeGroup (X i)),a.act (FreeGroup.lift (f i) x) (site i)=site i)
    (circle:∀e,a.act (r e) (mid e)=mid e)
    (left:∀e,t.Adj (a.act (L e)⁻¹ (site (D.src e))) (mid e))
    (right:∀e,t.Adj (mid e) (a.act (R e)⁻¹ (site (D.dst e))))
    (different:∀e,a.act (L e)⁻¹ (site (D.src e))≠a.act (R e)⁻¹ (site (D.dst e)))
    (stars:∀i (q s:Socket D (.inl i)) (x:FreeGroup (X i)),
      a.act (FreeGroup.lift (f i) x) (neighborAt D L R a mid q.snd)=neighborAt D L R a mid s.snd →
        q=s ∧ x∈Subgroup.zpowers (localRim D s.snd)) :
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j:=by
  let x:=site D.tree.tree.root
  let tree:=Reroot.at_ t x
  let act:=Reroot.action t a x
  apply framed_surface D ls no all f r L R leftWord rightWord act site mid oneEdge quad live tree.base.symm faithful fixed circle
  · exact fun e=>(tree.edges ..).mpr (left e)
  · exact fun e=>(tree.edges ..).mpr (right e)
  · exact different
  · have same {i:I} (s:Socket D (.inl i)):neighborAt D L R act mid s.snd=neighborAt D L R a mid s.snd:=by
      cases s with | mk _ s=>cases s <;> rfl
    intro i q s y eq
    apply stars i q s y
    rw [←same q,←same s]
    exact eq

#print axioms surface_at
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
