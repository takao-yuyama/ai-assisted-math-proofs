import WellNestedWordProblem.RelativeSurfaceMaps.RelativeGeometricTree
import WellNestedWordProblem.RelativeSurfaceMaps.CayleyElevationAtlas
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)
def DistinctCenters:Prop:=
  ∀x y:V,A.side (orbitOf a x)=false→A.side (orbitOf a y)=false→∀g:G,g≠1→a.act g x=x→a.act g y=y→x=y
variable (o:A.Old)
noncomputable abbrev rim (i:A.Port o):=valueAtPort A.domain o.val A.gen i
noncomputable def portSign (i:A.Port o):Bool:=A.sign (A.target ⟨o,i⟩) (A.opp ⟨o,i⟩)
noncomputable def positiveRim (i:A.Port o):Fix a (A.domain.point o.val):=signed (A.portSign o i) (A.rim o i)
noncomputable abbrev nbr (i:A.Port o):=(germ A.domain o.val i).dst

theorem positive_attached (i:A.Port o):
    (A.positiveRim o i:G)=(MulAut.conj (across A.domain o.val i)) ((A.root (A.target ⟨o,i⟩):G)^A.index ⟨o,i⟩):=by
  let p:A.Inc:=⟨o,i⟩
  let c:=A.target p
  let k:=A.opp p
  let b:=(A.root c:G)^A.index p
  let s:=A.portSign o i
  let f:=MulAut.conj (across A.domain o.val i)
  have core: (valueAtPort A.domain c.val A.gen k:G)=signed s b:=by
    have h:=congrArg Subtype.val (A.power c k)
    cases sig:A.sign c k <;>simpa [s,portSign,positiveRim,p,c,k,b,sig,signed] using h
  have rimEq:(A.rim o i:G)=f (signed s b):=(across_value A.domain o.val A.gen i).trans (congrArg f core)
  cases sig:s
  · change ((A.positiveRim o i):G)=f b
    have neg:A.positiveRim o i=(A.rim o i)⁻¹:=by change signed s _=_;rw [sig];rfl
    rw [neg,Subgroup.coe_inv,rimEq,sig];simp [signed]
  · have yes:A.positiveRim o i=A.rim o i:=by change signed s _=_;rw [sig];rfl
    rw [yes,rimEq,sig];rfl

theorem neighbor_side (i:A.Port o):A.side (orbitOf a (A.nbr o i))=false:=by
  have step:=across_site A.domain o.val i
  change A.side (orbitOf a (germ A.domain o.val i).dst)=false
  rw [←step,orbit_act,A.domain.class_point,A.alt,o.property];rfl

theorem rim_fixes (i:A.Port o):a.act (A.positiveRim o i:G) (A.nbr o i)=A.nbr o i:=by
  have z:(A.rim o i:G)∈Fix a (A.nbr o i):=rim_moves A.domain o.val A.gen i
  cases sig:A.portSign o i <;>simp only [positiveRim,sig,signed,Bool.false_eq_true,ite_false,ite_true,Subgroup.coe_inv]
  · exact (Fix a _).inv_mem z
  · exact z

theorem positive_separate (clean:A.DistinctCenters) (i j:A.Port o) (h:Fix a (A.domain.point o.val)) (n m:ℤ) (_:n≠0) (hm:m≠0)
    (eq:h*(A.positiveRim o i)^n*h⁻¹=(A.positiveRim o j)^m):
    i=j ∧ h∈Subgroup.zpowers (A.positiveRim o j):=by
  let u:=(A.positiveRim o j:G)^m
  have same:(h:G)*(A.positiveRim o i:G)^n*(h:G)⁻¹=u:=congrArg Subtype.val eq
  have non:u≠1:=by
    have fi:¬IsOfFinOrder (A.positiveRim o j):=by
      cases sig:A.portSign o j <;>simpa [positiveRim,sig,signed,isOfFinOrder_inv_iff] using A.live_port o j
    intro id
    apply hm
    exact injective_zpow_iff_not_isOfFinOrder.mpr fi (by apply Subtype.ext;simpa [u] using id)
  have fixL:a.act u (a.act (h:G) (A.nbr o i))=a.act (h:G) (A.nbr o i):=by
    rw [←same,←act_mul,inv_mul_cancel_right,act_mul]
    exact congrArg (a.act (h:G)) ((Fix a (A.nbr o i)).zpow_mem (A.rim_fixes o i) n)
  have fixR:a.act u (A.nbr o j)=A.nbr o j:=(Fix a _).zpow_mem (A.rim_fixes o j) m
  have id:=clean (a.act (h:G) (A.nbr o i)) (A.nbr o j) (by rw [orbit_act,A.neighbor_side]) (A.neighbor_side o j) u non fixL fixR
  obtain ⟨label,member⟩:=ground A.domain o.val A.gen A.no A.spans i j h id
  refine ⟨label,?_⟩
  cases sig:A.portSign o j <;>simpa [positiveRim,sig,signed,Subgroup.zpowers_inv] using member
#print axioms positive_separate
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
