import WNBassEssentialSurfaceMap
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G K J:Type} [Group G] [Group K] {A:BassSerre.CyclicVertex.CylinderAtlas G} {l:A.Old}
variable (φ:K→*Fix A.a (A.d.point l.val)) (port:J→BassSerre.CyclicVertex.Ports A.d l.val) (turn:J→Fix A.a (A.d.point l.val))
noncomputable def surfaceSite (j:J):A.V:=A.a.act (turn j) (BassSerre.CyclicVertex.germ A.d l.val (port j)).dst
include φ in
theorem same_coset (i j:J) (x:K):
    A.a.act (φ x:G) (surfaceSite port turn i)=surfaceSite port turn j ↔
      port i=port j ∧ (turn j)⁻¹*φ x*turn i∈Subgroup.zpowers (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j)):=by
  let u:Fix A.a (A.d.point l.val):=(turn j)⁻¹*φ x*turn i
  constructor
  · intro eq
    apply BassSerre.CyclicVertex.ground A.d l.val A.z A.no A.spans _ _ u
    change A.a.act (((turn j:G)⁻¹*(φ x:G))*(turn i:G)) _=_
    simpa only [surfaceSite,←BassSerre.act_mul,inv_mul_cancel,BassSerre.act_one,mul_assoc] using congrArg (A.a.act (turn j:G)⁻¹) eq
  · rintro ⟨id,n,hn⟩
    have stays:(BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j):G)∈Fix A.a (BassSerre.CyclicVertex.germ A.d l.val (port j)).dst:=BassSerre.CyclicVertex.rim_moves A.d l.val A.z _
    have pow:(BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j):G)^n∈Fix A.a (BassSerre.CyclicVertex.germ A.d l.val (port j)).dst:=(Fix A.a _).zpow_mem stays n
    have value:((BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j)):G)^n=u.val:=congrArg Subtype.val hn
    rw [value] at pow
    change A.a.act (u:G) (BassSerre.CyclicVertex.germ A.d l.val (port j)).dst=(BassSerre.CyclicVertex.germ A.d l.val (port j)).dst at pow
    unfold surfaceSite
    rw [id,←BassSerre.act_mul]
    have eq:=congrArg (A.a.act (turn j:G)) pow
    change A.a.act _ (A.a.act (((turn j:G)⁻¹*(φ x:G))*(turn i:G)) _) = _ at eq
    simpa only [←BassSerre.act_mul,mul_assoc,mul_inv_cancel_left] using eq
#print axioms same_coset
end WellNestedWordProblem.RelativeSurfaceMaps
