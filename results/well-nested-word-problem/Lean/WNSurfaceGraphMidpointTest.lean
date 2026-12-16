import WNSurfaceGraphMidpointLocal
import WNSurfaceGraphMidpointObstruction
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon MullerSchupp.GroupTree WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls) (d:Full D H) (a:Action H U t) (loc:I⊕E→U)

def fixer (v:U) : Subgroup H where
  carrier:={x | a.act x v=v}
  one_mem':=act_one ..
  mul_mem':=by intro x y h k; change a.act (x*y) v=v; rw [act_mul,k,h]
  inv_mem':=by intro x h; change a.act x⁻¹ v=v; simpa only [←act_mul,inv_mul_cancel,act_one] using (congrArg (a.act x⁻¹) h).symm

include no all in
/-- All tests use ordinary peripheral words in the supplied free
vertex coordinates, before choosing a common basepoint. -/
theorem surface_from_local [Fintype E] [Finite (Vert X)] (oneEdge:E) (quad:Quadratic (vertexWords D ls))
    (live:∀e,¬IsOfFinOrder (value (d.vertex (D.src e)) (D.front e)))
    (root:loc (.inl D.tree.tree.root)=t.root)
    (faithful:Function.Injective (FreeGroup.lift (d.vertex D.tree.tree.root)))
    (fixed:∀i (x:FreeGroup (X i)),a.act (FreeGroup.lift (d.vertex i) x) (loc (.inl i))=loc (.inl i))
    (midfix:∀e,a.act (value (d.vertex (D.src e)) (D.front e)) (loc (.inr e))=loc (.inr e))
    (left:∀e,t.Adj (loc (.inl (D.src e))) (loc (.inr e)))
    (right:∀e,t.Adj (loc (.inr e)) (a.act (d.seam e) (loc (.inl (D.dst e)))))
    (different:∀e,loc (.inl (D.src e))≠a.act (d.seam e) (loc (.inl (D.dst e))))
    (stars:∀i (u w:Socket D (.inl i)) (x:FreeGroup (X i)),
      a.act (FreeGroup.lift (d.vertex i) x) (rawNeighbor D d a loc u)=rawNeighbor D d a loc w →
        u=w ∧ x∈Subgroup.zpowers (localRim D w.snd)) :
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j := by
  let φ:=basedHom D ls all d
  let site:=siteAt D d a loc
  let p:=fun i=>site (.inl i)
  let m:=fun e=>site (.inr e)
  have sites:locations p m=site:=by funext u; cases u <;> rfl
  have right_eq (e:E) : a.act (φ (seam D ls all e)) (p (D.dst e))=
      a.act (frame D d (.inr e)) (a.act (d.seam e) (loc (.inl (D.dst e)))) :=
    framed_neighbor D ls all d a loc ⟨_,Half.leave e⟩
  apply closed_subgroup D ls no all a φ p m oneEdge quad
  · intro e h
    obtain ⟨k,hk,hp⟩:=isOfFinOrder_iff_pow_eq_one.mp h
    let g:=frame D d (.inl (D.src e))
    let v:=value (d.vertex (D.src e)) (D.front e)
    have eq:φ (first D ls all e)=(MulAut.conj g) v:=framed_first D ls all d e
    rw [eq,←map_pow] at hp
    exact live e (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,(MulAut.conj g).injective (hp.trans (map_one _).symm)⟩)
  · simpa only [p,site,siteAt,frame,Sum.elim_inl,gauge_root,act_one] using root
  · intro x y eq
    apply faithful
    change φ (FreeGroup.lift _ x)=φ (FreeGroup.lift _ y) at eq
    simpa only [φ,framed_vertex,frame,Sum.elim_inl,gauge_root,one_mul,inv_one,mul_one] using eq
  · intro i k; exact raw_fixed D ls all d a loc i (fixed i) k
  · rintro e ⟨k,n,hn⟩
    change a.act (φ k) (m e)=m e
    rw [←hn,map_zpow]
    have base:φ (first D ls all e)∈fixer a (m e) := by
      change a.act (φ (first D ls all e)) (m e)=m e
      simpa only [φ,framed_first,m,site,siteAt,frame,Sum.elim_inr,Sum.elim_inl,←act_mul,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using congrArg (a.act (gauge D.tree d.seam (D.src e))) (midfix e)
    exact (fixer a _).zpow_mem base n
  · intro e; exact a.edge (frame D d (.inr e)) (left e)
  · intro e; rw [right_eq]; exact a.edge (frame D d (.inr e)) (right e)
  · intro e eq; rw [right_eq] at eq; exact different e (cancel_act a _ eq)
  · intro i; rw [sites]; exact raw_stars D ls all d a loc i (stars i)

#print axioms surface_from_local
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
