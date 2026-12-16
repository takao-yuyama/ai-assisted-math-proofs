import WNSurfaceGraphRealizedMatching
import WNSurfaceGraphWeightedSeams
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
attribute [local instance] WNPlane.projectInstance
variable {I E C H U:Type} {X J:I→Type} [Group H] {t:Rooted U} {a:Action H U t}
variable (B:BoundarySystem a X J C)
def BoundarySystem.restrict (S:Set I):BoundarySystem a (fun i:S=>X i.val) (fun i:S=>J i.val) C where
  w i:=B.w i.val
  once i:=B.once i.val
  f i:=B.f i.val
  faithful i:=B.faithful i.val
  site i:=B.site i.val
  fixed i:=B.fixed i.val
  elem:=B.elem
  mid:=B.mid
  live:=B.live
  stays:=B.stays
  land b:=B.land ⟨b.1.val,b.2⟩
  frame b:=B.frame ⟨b.1.val,b.2⟩
  flag b:=B.flag ⟨b.1.val,b.2⟩
  reads b:=B.reads ⟨b.1.val,b.2⟩
  adj b:=B.adj ⟨b.1.val,b.2⟩
  stars i:=B.stars i.val
theorem BoundarySystem.sew_component [Finite I] [Finite E] [∀i,Finite (X i)] (p:E×Bool≃(i:I)×J i) (e:E)
    (same:∀v,B.land (p (v,false))=B.land (p (v,true))) (sg:∀v b,B.flag (p (v,b))=b)
    (distinct:∀v,B.approach (p (v,true))≠B.approach (p (v,false))):
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j:=by
  classical
  let c:=(seamGraph p).connectedComponentMk (source p e)
  let E':=EdgesOn p c
  let edge:E':=⟨e,rfl⟩
  let pp:=narrowed p c
  let erase:((i:c)×J i.val)→(i:I)×J i:=fun q=>⟨q.1.val,q.2⟩
  have back (k:E') (b:Bool):erase (pp (k,b))=p (k.val,b):=by cases b <;> rfl
  obtain ⟨T,_⟩:=component_tree p c ⟨source p e,rfl⟩
  let _ : Fintype E':=Fintype.ofFinite _
  apply (B.restrict c.supp).sew_tree pp T edge
  · intro v; change B.land (erase (pp (v,false)))=B.land (erase (pp (v,true))); rw [back,back,same]
  · intro v b; change B.flag (erase (pp (v,b)))=b; rw [back,sg]
  · intro v
    change B.approach (erase (pp (v,true)))≠B.approach (erase (pp (v,false)))
    rw [back,back]; exact distinct _
theorem BoundarySystem.sew [Finite I] [∀i,Finite (X i)] [∀i,Finite (J i)] (edge:(i:I)×J i) (r:Equiv.Perm ((i:I)×J i))
    (mates:∀b,B.land (r b)=B.land b ∧ B.approach (r b)≠B.approach b):
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j:=by
  let p:=Seam.matched r B.flag
  apply B.double.sew_component p edge
  · intro v; exact (mates v).1
  · intro v b
    cases b with
    | true=>change (B.flag v==B.flag v)=true; simp
    | false=>change (Bool.not (B.flag (r v)) == B.flag (r v))=false; cases B.flag (r v) <;> rfl
  · exact fun v=>(mates v).2.symm
#print axioms BoundarySystem.sew
end WellNestedWordProblem.SurfaceGraph.Sewing
