import WNSurfaceGraphSeamCoordinates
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
theorem framed_surface [Fintype E] [Finite (Vert X)] (oneEdge:E) (quad:Quadratic (vertexWords D ls))
    (live:∀e,¬IsOfFinOrder (r e)) (root:site D.tree.tree.root=t.root)
    (faithful:Function.Injective (FreeGroup.lift (f D.tree.tree.root)))
    (fixed:∀i (x:FreeGroup (X i)),a.act (FreeGroup.lift (f i) x) (site i)=site i)
    (circle:∀e,a.act (r e) (mid e)=mid e)
    (left:∀e,t.Adj (a.act (L e)⁻¹ (site (D.src e))) (mid e))
    (right:∀e,t.Adj (mid e) (a.act (R e)⁻¹ (site (D.dst e))))
    (different:∀e,a.act (L e)⁻¹ (site (D.src e))≠a.act (R e)⁻¹ (site (D.dst e)))
    (stars:∀i (q s:Socket D (.inl i)) (x:FreeGroup (X i)),
      a.act (FreeGroup.lift (f i) x) (neighborAt D L R a mid q.snd)=neighborAt D L R a mid s.snd →
        q=s ∧ x∈Subgroup.zpowers (localRim D s.snd)) :
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j := by
  let d:=joined D f r L R leftWord rightWord
  let v:=chartSite L a site mid
  apply surface_from_local D ls no all d a v oneEdge quad _ root faithful fixed _ _ _ _ _
  · intro e h
    obtain ⟨k,pos,eq⟩:=isOfFinOrder_iff_pow_eq_one.mp h
    change (value (f (D.src e)) (D.front e))^k=1 at eq
    rw [leftWord] at eq
    change ((MulAut.conj (L e)) (r e))^k=1 at eq
    rw [←map_pow] at eq
    exact live e (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,(MulAut.conj _).injective (eq.trans (map_one _).symm)⟩)
  · intro e; exact fixed_rim D f r L leftWord a site mid e (circle e)
  · intro e; exact left_neighbor D L a site mid e (left e)
  · intro e; exact right_neighbor D L R a site mid e (right e)
  · intro e; exact distinct_neighbors D L R a site e (different e)
  · intro i q s x hit
    change a.act (FreeGroup.lift (f i) x) (rawNeighbor D d a v q)=rawNeighbor D d a v s at hit
    rw [show rawNeighbor D d a v q=neighborAt D L R a mid q.snd from neighbor_eq D f r L R leftWord rightWord a site mid i q,
        show rawNeighbor D d a v s=neighborAt D L R a mid s.snd from neighbor_eq D f r L R leftWord rightWord a site mid i s] at hit
    exact stars i q s x hit

#print axioms framed_surface
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
