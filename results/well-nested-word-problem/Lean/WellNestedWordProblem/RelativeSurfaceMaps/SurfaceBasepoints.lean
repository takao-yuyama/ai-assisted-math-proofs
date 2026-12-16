import WNSurfaceGraphGluingModels
namespace WellNestedWordProblem.SurfaceGraph.OpenSurface
variable {A B:Type} [Group A] [Group B]

def conjugated {p P:A} {q Q:B} (s:A) (t:B) (hp:P=s*p*s⁻¹) (hq:Q=t*q*t⁻¹):
    Edge.Union P Q→*Edge.Union p q:=
  Edge.merge ((Edge.lhs p q).comp (MulAut.conj s⁻¹).toMonoidHom)
    ((Edge.rhs p q).comp (MulAut.conj t⁻¹).toMonoidHom) (by
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,hp,hq,inv_inv]
      simpa [mul_assoc] using Edge.opposite p q)

theorem conjugated_left {p P:A} {q Q:B} (s:A) (t:B) (hp:P=s*p*s⁻¹) (hq:Q=t*q*t⁻¹) (x:A):
    conjugated s t hp hq (Edge.lhs P Q x)=Edge.lhs p q (s⁻¹*x*s):=by
  change ((Edge.lhs p q).comp (MulAut.conj s⁻¹).toMonoidHom) x=_
  simp [MulAut.conj_apply]

theorem conjugated_right {p P:A} {q Q:B} (s:A) (t:B) (hp:P=s*p*s⁻¹) (hq:Q=t*q*t⁻¹) (x:B):
    conjugated s t hp hq (Edge.rhs P Q x)=Edge.rhs p q (t⁻¹*x*t):=by
  change ((Edge.rhs p q).comp (MulAut.conj t⁻¹).toMonoidHom) x=_
  simp [MulAut.conj_apply]

theorem conjugated_inverse {p P:A} {q Q:B} (s:A) (t:B) (hp:P=s*p*s⁻¹) (hq:Q=t*q*t⁻¹)
    (hp':p=s⁻¹*P*s⁻¹⁻¹) (hq':q=t⁻¹*Q*t⁻¹⁻¹):
    (conjugated s⁻¹ t⁻¹ hp' hq').comp (conjugated s t hp hq)=.id _:=by
  apply Edge.union_ext
  · ext x; change conjugated s⁻¹ t⁻¹ hp' hq' (conjugated s t hp hq (Edge.lhs _ _ x))=_
    rw [conjugated_left,conjugated_left];simp [mul_assoc]
  · ext x; change conjugated s⁻¹ t⁻¹ hp' hq' (conjugated s t hp hq (Edge.rhs _ _ x))=_
    rw [conjugated_right,conjugated_right];simp [mul_assoc]

def reframe {p P:A} {q Q:B} (s:A) (t:B) (hp:P=s*p*s⁻¹) (hq:Q=t*q*t⁻¹):
    Edge.Union P Q≃*Edge.Union p q:=by
  have hp':p=s⁻¹*P*s⁻¹⁻¹:=by rw [hp];group
  have hq':q=t⁻¹*Q*t⁻¹⁻¹:=by rw [hq];group
  let f:=conjugated s t hp hq
  let k:=conjugated s⁻¹ t⁻¹ hp' hq'
  refine {toFun:=f,invFun:=k,map_mul':=f.map_mul,left_inv:=DFunLike.congr_fun (conjugated_inverse s t hp hq hp' hq'),right_inv:=?_}
  have other:f.comp k=.id _:=by
    apply Edge.union_ext
    · ext x; change conjugated s t hp hq (conjugated s⁻¹ t⁻¹ hp' hq' (Edge.lhs _ _ x))=_
      rw [conjugated_left,conjugated_left];simp [mul_assoc]
    · ext x; change conjugated s t hp hq (conjugated s⁻¹ t⁻¹ hp' hq' (Edge.rhs _ _ x))=_
      rw [conjugated_right,conjugated_right];simp [mul_assoc]
  exact DFunLike.congr_fun other

/-- Change the carrier of a surface presentation while keeping the
actual images of all its peripheral generators. -/
noncomputable def carry (m:Model A g b) (e:A≃*B):Model B g b where
  param:=by
    intro G _
    let change:(B→*G)≃(A→*G):={
      toFun:=fun h=>h.comp e.toMonoidHom,invFun:=fun h=>h.comp e.symm.toMonoidHom,
      left_inv:=fun h=>MonoidHom.ext (fun x=>by simp),right_inv:=fun h=>MonoidHom.ext (fun x=>by simp)}
    exact change.trans m.param
  natural f k:=m.natural (f.comp e.toMonoidHom) k

theorem carry_boundary (m:Model A g b) (e:A≃*B) (j:Fin b):
    (carry m e).generators.boundary j=e (m.generators.boundary j):=by
  change (m.param e.toMonoidHom).boundary j=_
  rw [m.apply];rfl

#print axioms reframe
#print axioms carry_boundary
end WellNestedWordProblem.SurfaceGraph.OpenSurface
