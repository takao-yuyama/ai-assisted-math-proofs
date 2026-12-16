import WNBassAtlasPorts
import WNBassCyclicFrames
import WNSurfaceGraphCoveredFreeStars
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] (A:BassSerre.CyclicVertex.CylinderAtlas G) (l:A.Old)

/-- An orientable source surface given by a free spine and its boundary
words. All peripheral cosets are taken in the actual old vertex group. -/
structure Chart where
  X:Type
  [basisFinite:Fintype X]
  J:Type
  [rimsFinite:Fintype J]
  w:J→Word X
  once:Function.Bijective (letterAt w)
  hom:FreeGroup X→*Fix A.a (A.d.point l.val)
  faithful:Function.Injective hom
  port:J→BassSerre.CyclicVertex.Ports A.d l.val
  degree:J→ℕ
  positive:∀j,0<degree j
  sign:J→Bool
  turn:J→Fix A.a (A.d.point l.val)
  reads:∀j,hom (value FreeGroup.of (w j))=turn j*(signed (sign j) (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j)))^(degree j)*(turn j)⁻¹
  essential:∀i j x,port i=port j→(turn j)⁻¹*hom x*turn i∈Subgroup.zpowers (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j))→
    i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (w j))
attribute [instance] Chart.basisFinite Chart.rimsFinite
variable {A l} (P:Chart A l)
noncomputable def Chart.toGroup:FreeGroup P.X→*G:=(Fix A.a (A.d.point l.val)).subtype.comp P.hom
noncomputable def Chart.neighbor (j:P.J):A.V:=A.a.act (P.turn j) (BassSerre.CyclicVertex.germ A.d l.val (P.port j)).dst
theorem Chart.stars (i j:P.J) (x:FreeGroup P.X) (hit:A.a.act (P.toGroup x) (P.neighbor i)=P.neighbor j):
    i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (P.w j)):=by
  let y:Fix A.a (A.d.point l.val):=(P.turn j)⁻¹*P.hom x*P.turn i
  have hy:A.a.act (y:G) (BassSerre.CyclicVertex.germ A.d l.val (P.port i)).dst=(BassSerre.CyclicVertex.germ A.d l.val (P.port j)).dst:=by
    change A.a.act (((P.turn j:G)⁻¹*(P.toGroup x))*(P.turn i:G)) _=_
    simpa only [Chart.neighbor,←BassSerre.act_mul,inv_mul_cancel,BassSerre.act_one,mul_assoc] using congrArg (A.a.act (P.turn j:G)⁻¹) hit
  obtain ⟨id,mem⟩:=BassSerre.CyclicVertex.ground A.d l.val A.z A.no A.spans _ _ y hy
  exact P.essential i j x id mem
theorem Chart.frame (j:P.J) (k:ℤ):
    ∃b:Bool,P.toGroup (value FreeGroup.of (P.w j))=
      let i:=P.port j
      let g:=A.base (A.target l i)
      let h:=BassSerre.CyclicVertex.socketFrame A.d l.val i (P.turn j) g k
      h*signed b ((g:G)^(A.weight l i*P.degree j))*h⁻¹:=by
  let i:=P.port j
  let g:=A.base (A.target l i)
  let r:=A.weight l i
  let n:=P.degree j
  let z:=BassSerre.CyclicVertex.valueAtPort A.d l.val A.z i
  have eq:P.toGroup (value FreeGroup.of (P.w j))=(P.turn j:G)*(signed (P.sign j) (z:G))^n*(P.turn j:G)⁻¹:=by
    have h:=congrArg Subtype.val (P.reads j)
    cases s:P.sign j <;> simpa [signed,s,z,i,n,Chart.toGroup] using h
  obtain ⟨a,ha⟩:∃a:Bool,BassSerre.CyclicVertex.valueAtPort A.d (BassSerre.CyclicVertex.far A.d l.val i) A.z (BassSerre.CyclicVertex.opposite A.d l.val i)=signed a (g^r):=by
    rcases A.power (A.target l i) (BassSerre.CyclicVertex.opposite A.d l.val i) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let F:=BassSerre.CyclicVertex.socketFrame A.d l.val i (P.turn j) g k
  let d:ℤ:=if a then r else -(r:ℤ)
  let e:ℤ:=if P.sign j then n else -(n:ℤ)
  have hd:BassSerre.CyclicVertex.valueAtPort A.d (BassSerre.CyclicVertex.far A.d l.val i) A.z (BassSerre.CyclicVertex.opposite A.d l.val i)=g^d:=by
    cases ha':a <;> simpa [signed,d,ha'] using ha
  have he:(signed (P.sign j) (z:G))^n=(z:G)^e:=by
    cases hs:P.sign j <;> simp [hs,signed,e,inv_pow]
  have hc: (g:G)^(d*e)=signed (a==P.sign j) ((g:G)^(r*n)):=by
    have cast:(r:ℤ)*(n:ℤ)=(r*n:ℕ):=by exact_mod_cast (rfl:r*n=r*n)
    cases ha':a <;> cases hs:P.sign j <;> simp only [d,e,ha',hs,ite_true,ite_false,Bool.false_eq_true,neg_mul,mul_neg,neg_neg,cast,zpow_natCast,zpow_neg] <;> rfl
  refine ⟨a==P.sign j,eq.trans ?_⟩
  rw [he,BassSerre.CyclicVertex.socket_value A.d l.val i (P.turn j) g A.z k d e hd,hc]
#print axioms Chart.stars
#print axioms Chart.frame
end WellNestedWordProblem.RelativeSurfaceMaps
