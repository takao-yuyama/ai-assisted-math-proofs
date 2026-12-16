import WellNestedWordProblem.RelativeSurfaceMaps.BoundaryRotation
import WNSurfaceGraphFoldedMass
namespace WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {I J:Type} [Fintype I] [Fintype J] (toRim:J→I) (onto:Function.Surjective toRim)
noncomputable instance partsFinite:Fintype (Parts toRim onto):=Fintype.ofFinite _
noncomputable instance rimsFinite (p:Parts toRim onto):Fintype (Rims toRim onto p):=by cases p <;> dsimp [Rims] <;> infer_instance
noncomputable def labels : (((i:I)×Fiber toRim i)×Bool)≃J×Bool:=by
  let name:((i:I)×Fiber toRim i)≃J:=Equiv.sigmaFiberEquiv toRim
  let t (b:Bool):Equiv.Perm ((i:I)×Fiber toRim i):=Equiv.sigmaCongrRight (fun i=>perm toRim i b)
  exact {toFun:=fun q=>(name (t q.2 q.1),q.2),invFun:=fun y=>((t y.2).symm (name.symm y.1),y.2),
         left_inv:=fun _=>by simp,right_inv:=fun _=>by simp}
abbrev At:= (p:Parts toRim onto)×Rims toRim onto p
noncomputable def register : At toRim onto≃J×Bool:=(physical toRim onto).symm.trans (labels toRim)
theorem home (q:At toRim onto):(register toRim onto q).1=name toRim onto q.1 q.2:=by
  obtain ⟨x,rfl⟩:=(physical toRim onto).surjective q
  rw [register,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (named toRim onto x).symm
noncomputable def pages (j:J):WellNestedWordProblem.SurfaceGraph.Seam.Ends (fun q:At toRim onto=>name toRim onto q.1 q.2) j≃Bool where
  toFun q:=(register toRim onto q.val).2
  invFun b:=⟨(register toRim onto).symm (j,b),(home toRim onto _).symm.trans (congrArg Prod.fst ((register toRim onto).apply_symm_apply (j,b)))⟩
  left_inv q:=by
    apply Subtype.ext; apply (register toRim onto).injective; rw [Equiv.apply_symm_apply]
    exact Prod.ext (q.property.symm.trans (home toRim onto _).symm) rfl
  right_inv b:=congrArg Prod.snd ((register toRim onto).apply_symm_apply (j,b))
theorem touches (j:J):WellNestedWordProblem.SurfaceGraph.Seam.total (fun q:At toRim onto=>name toRim onto q.1 q.2) (fun _=>1) j=2:=by
  classical
  rw [WellNestedWordProblem.SurfaceGraph.Seam.sum_over]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_bool] using Fintype.card_congr (pages toRim onto j)
#print axioms touches
end WellNestedWordProblem.RelativeSurfaceMaps.Rotation
