import WNBassEssentialSurfaceMap
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G Q:Type} [Group G] [Group Q] [Finite Q] {A:BassSerre.CyclicVertex.CylinderAtlas G} {l:A.Old} (P:Chart A l)
variable (π:FreeGroup P.X→*Q) (T:Tree π) (rt:T.tree.root=1)
noncomputable abbrev Chart.up:=coveredMap π T rt P.toGroup
noncomputable def Chart.transform (b:Boundary π P.w):=P.hom (conjugator π T P.w b)*P.turn b.1
noncomputable def Chart.coverFrame (b:Boundary π P.w) (k:ℤ):=
  BassSerre.CyclicVertex.socketFrame A.d l.val (P.port b.1) (P.transform π T b) (A.base (A.target l (P.port b.1))) k
theorem Chart.cover_neighbor (b:Boundary π P.w) (k:ℤ):A.a.act (P.coverFrame π T b k) (A.d.point (A.target l (P.port b.1)).val)=
    coveredNeighbor π T P.toGroup A.a P.w P.neighbor b:=by
  apply (BassSerre.CyclicVertex.socket_center A.d l.val (P.port b.1) (P.transform π T b) (A.base (A.target l (P.port b.1))) k).trans
  change A.a.act ((P.toGroup _)*(P.turn b.1:G)) _=_
  rw [BassSerre.act_mul]; rfl
theorem Chart.cover_direction (b:Boundary π P.w) (k:ℤ):A.a.act (P.coverFrame π T b k)⁻¹ (A.d.point l.val)=
    A.a.act ((A.base (A.target l (P.port b.1)):G)^k) (BassSerre.CyclicVertex.germ A.d (BassSerre.CyclicVertex.far A.d l.val (P.port b.1)) (BassSerre.CyclicVertex.opposite A.d l.val (P.port b.1))).dst:=BassSerre.CyclicVertex.socket_direction ..
theorem Chart.cover_reads (b:Boundary π P.w) (k:ℤ):
    ∃s:Bool,P.up π T rt (value FreeGroup.of (coveredWord π T P.w b))=
      let i:=P.port b.1
      let h:=P.coverFrame π T b k
      h*signed s ((A.base (A.target l i):G)^((A.weight l i*P.degree b.1)*orderOf (π (value FreeGroup.of (P.w b.1)))))*h⁻¹:=by
  let i:=P.port b.1
  let g:=A.base (A.target l i)
  let f:=BassSerre.CyclicVertex.socketFrame A.d l.val i (P.turn b.1) g k
  let a:=P.toGroup (conjugator π T P.w b)
  let n:=A.weight l i*P.degree b.1
  let e:=orderOf (π (value FreeGroup.of (P.w b.1)))
  obtain ⟨s,eq⟩:=P.frame b.1 k
  change P.toGroup (value FreeGroup.of (P.w b.1))=f*signed s ((g:G)^n)*f⁻¹ at eq
  have image:P.up π T rt (value FreeGroup.of (coveredWord π T P.w b))=a*(P.toGroup (value FreeGroup.of (P.w b.1)))^e*a⁻¹:=by
    change P.toGroup (((basis π T rt) (value FreeGroup.of (coveredWord π T P.w b))).val)=_
    rw [show ((basis π T rt) (value FreeGroup.of (coveredWord π T P.w b))).val=
      conjugator π T P.w b * (value FreeGroup.of (P.w b.1))^e*(conjugator π T P.w b)⁻¹ from orbit_value π T rt _ _,map_mul,map_mul,map_pow,map_inv]
  have frame:P.coverFrame π T b k=a*f:=by
    change ((a*(P.turn b.1:G))*BassSerre.CyclicVertex.across A.d l.val i)*(g:G)^(-k)=a*(((P.turn b.1:G)*BassSerre.CyclicVertex.across _ _ _)*(g:G)^(-k))
    group
  have h:(f*signed s ((g:G)^n)*f⁻¹)^e=f*signed s ((g:G)^(n*e))*f⁻¹:=by
    change ((MulAut.conj f) (signed s ((g:G)^n)))^e=_
    rw [←map_pow]
    cases s <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,inv_pow,←pow_mul,MulAut.conj_apply]
  refine ⟨s,image.trans ?_⟩
  change a*(P.toGroup _)^e*a⁻¹=P.coverFrame π T b k*signed s ((g:G)^(n*e))*(P.coverFrame π T b k)⁻¹
  rw [eq,h,frame]; group
#print axioms Chart.cover_reads
end WellNestedWordProblem.RelativeSurfaceMaps
