import WNSurfaceGraphVertexTest
import WNSurfaceGraphMidpointStars
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (ls:List E) (all:∀e,e∈ls) (d:Full D H)

noncomputable def basedHom := realize D ls all (norm d)
noncomputable def frame : I⊕E→H := Sum.elim (gauge D.tree d.seam) (fun e=>gauge D.tree d.seam (D.src e))
def rawJump : {u v:I⊕E}→Half D u v→H
  | _,_,.enter _|_,_,.escape _=>1
  | _,_,.leave e=>d.seam e
  | _,_,.return_ e=>(d.seam e)⁻¹

theorem framed_jump {u v:I⊕E} (e:Half D u v) : basedHom D ls all d ((graph D ls all).jump e)=
    frame D d u*rawJump D d e*(frame D d v)⁻¹ := by
  cases e with
  | enter e=>simp [graph,rawJump,frame]
  | escape e=>simp [graph,rawJump,frame]
  | leave e=>exact realize_seam D ls all (norm d) e
  | return_ e=>
    change basedHom D ls all d (seam D ls all e)⁻¹=_
    rw [map_inv,show basedHom D ls all d (seam D ls all e)=(norm d).seam e from realize_seam D ls all (norm d) e]
    simp [norm,reduced,rawJump,frame,mul_assoc]

theorem framed_vertex (i:I) (x:FreeGroup (X i)) :
    basedHom D ls all d (FreeGroup.lift ((names D ls all).vertex i) x)=
      frame D d (.inl i)*FreeGroup.lift (d.vertex i) x*(frame D d (.inl i))⁻¹ := by
  have linear:=DFunLike.congr_fun (realize_local D ls all (norm d) i) x
  refine linear.trans ?_
  let q:=frame D d (.inl i)
  have eq:FreeGroup.lift ((norm d).vertex i)=(MulAut.conj q).toMonoidHom.comp (FreeGroup.lift (d.vertex i)) := by
    apply FreeGroup.ext_hom; intro j; simp [norm,q,frame]
  rw [eq]; rfl

theorem framed_first (e:E) : basedHom D ls all d (first D ls all e)=
    frame D d (.inl (D.src e))*value (d.vertex (D.src e)) (D.front e)*(frame D d (.inl (D.src e)))⁻¹ := by
  have test:=framed_vertex D ls all d (D.src e) (value FreeGroup.of (D.front e))
  have left : FreeGroup.lift ((names D ls all).vertex (D.src e)) (value FreeGroup.of (D.front e))=first D ls all e :=
    local_rim D ls all (Arrow.front e)
  rw [left,←val_map] at test
  exact test.trans (by congr 3; funext j; simp)

variable (a:Action H U t) (loc:I⊕E→U)
noncomputable def siteAt (p:I⊕E) := a.act (frame D d p) (loc p)
def rawNeighbor {v:I⊕E} (q:Socket D v) := a.act (rawJump D d q.snd) (loc q.fst)
theorem framed_neighbor {v:I⊕E} (q:Socket D v) : nbr D ls all a (basedHom D ls all d) (siteAt D d a loc) q=
    a.act (frame D d v) (rawNeighbor D d a loc q) := by
  simp only [nbr,siteAt,rawNeighbor,framed_jump,←act_mul,mul_assoc,inv_mul_cancel,mul_one]

#print axioms framed_neighbor
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
