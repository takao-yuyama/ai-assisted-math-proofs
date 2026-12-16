import WNBassGeometricSource
import WNBassAdmissibleSurfaceFamily
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] (A:BassSerre.CyclicVertex.CylinderAtlas G)
structure Sources where
  V:A.Old→Type
  [finite:∀l,Fintype (V l)]
  piece:∀l,V l→Source A l
  sheets:A.Old→ℕ
  pos:∀l,0<sheets l
  uniform:∀l p,total (fun j:(v:V l)×(piece l v).J=>(piece l j.1).port j.2)
      (fun j=>(piece l j.1).degree j.2) p=sheets l
attribute [instance] Sources.finite
variable {A} (F:Sources A)
noncomputable abbrev Sources.lifted (l:A.Old) (v:F.V l):=(F.piece l v).two_sheets.some
abbrev Sources.Part (l:A.Old):=(v:F.V l)×(F.lifted l v).V
noncomputable abbrev Sources.chart (l:A.Old) (v:F.Part l):=(F.lifted l v.1).chart v.2
abbrev Sources.Base (l:A.Old):=(v:F.V l)×(F.piece l v).J
abbrev Sources.Up (l:A.Old):=(v:F.Part l)×(F.chart l v).J
noncomputable def Sources.doubled (l:A.Old):F.Base l×Bool≃F.Up l where
  toFun | (⟨v,j⟩,b)=>let up:=(F.lifted l v).ends (j,b); ⟨⟨v,up.1⟩,up.2⟩
  invFun | ⟨⟨v,u⟩,j⟩=>let q:=(F.lifted l v).ends.symm ⟨u,j⟩; (⟨v,q.1⟩,q.2)
  left_inv:=by rintro ⟨⟨v,j⟩,b⟩; simp
  right_inv:=by
    rintro ⟨⟨v,u⟩,j⟩
    let pack:((y:(F.lifted l v).V)×((F.lifted l v).chart y).J)→F.Up l:=fun z=>⟨⟨v,z.1⟩,z.2⟩
    exact congrArg pack ((F.lifted l v).ends.apply_symm_apply ⟨u,j⟩)
def restrictEquiv {X Y Z:Type} (e:X≃Y) (f:X→Z) (g:Y→Z) (eq:∀x,g (e x)=f x) (z:Z):Ends f z≃Ends g z where
  toFun x:=⟨e x.val,(eq x.val).trans x.property⟩
  invFun y:=⟨e.symm y.val,(eq _).symm.trans ((congrArg g (e.apply_symm_apply y.val)).trans y.property)⟩
  left_inv x:=Subtype.ext (e.symm_apply_apply _)
  right_inv y:=Subtype.ext (e.apply_symm_apply _)
private def doubledFiber {X Z:Type} (port:X→Z) (p:Z):Ends port p×Bool≃Ends (fun z:X×Bool=>port z.1) p where
  toFun z:=⟨(z.1.val,z.2),z.1.property⟩
  invFun z:=(⟨z.val.1,z.property⟩,z.val.2)
  left_inv _:=rfl
  right_inv _:=rfl
include F in
theorem Sources.normalized : Nonempty (Family A):=by
  classical
  refine ⟨{component:=F.Part,chart:=F.chart,sheets:=fun l=>2*F.sheets l,positive:=fun l=>Nat.mul_pos (by decide) (F.pos l),admissible:=?_}⟩
  intro l p
  let port (j:F.Base l):=(F.piece l j.1).port j.2
  let wt (j:F.Base l):=(F.piece l j.1).degree j.2
  let tag (j:F.Up l):=(F.chart l j.1).port j.2
  let wgt (j:F.Up l):=(F.chart l j.1).degree j.2
  let e:=F.doubled l
  have name (j:F.Base l×Bool):tag (e j)=port j.1:=(F.lifted l j.1.1).whereAt _
  have degree (j:F.Base l×Bool):wgt (e j)=wt j.1:=(F.lifted l j.1.1).weight _
  let eq:Ends port p×Bool≃Ends tag p:=(doubledFiber port p).trans (restrictEquiv e _ tag name p)
  change total tag wgt p=2*F.sheets l
  rw [sum_over]
  calc _ = ∑b:Ends port p×Bool,wt b.1.val := (Fintype.sum_equiv eq _ _ (fun v=>(degree (v.1.val,v.2)).symm)).symm
       _ = 2*total port wt p := by rw [Fintype.sum_prod_type,sum_over,Finset.mul_sum]; simp [two_mul]
       _ = 2*F.sheets l := congrArg (2*·) (F.uniform l p)
#print axioms Sources.normalized
end WellNestedWordProblem.RelativeSurfaceMaps
