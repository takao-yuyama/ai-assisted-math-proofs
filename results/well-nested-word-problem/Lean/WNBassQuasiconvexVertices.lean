import WNGeometryQuasiconvexGenerators
import WNGeometryQuasiconvexTransport
import WNMinimalRankSubgroup
import WNBassGeometricPorts
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
open MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G K V T:Type} [Group G] [Group K] {t:Rooted V} {a:Action K V t} {ev:T→G}

theorem fg_of_convex_image (m:MullerSchupp.CenterGeometry.Marking ev) (ι:K→*G) (inj:Function.Injective ι) (H:Subgroup K) (P:ℕ)
    (conv:SetConvex (wordDistance m) (ι '' (H:Set K)) P) : Group.FG H := by
  let S:=ι '' (H:Set K)
  let property (g:Group G):Prop:=letI:=g; ∀U:Subgroup G,(U:Set G)=S → U.FG
  have geo:property (Electric.Combing.toGroup G):=by
    let _ :=Electric.Combing.toGroup G
    intro U eq
    apply finite_generators m U P
    change SetConvex (wordDistance m) (U:Set G) P
    rw [eq]; exact conv
  have same:Electric.Combing.toGroup G=(inferInstance:Group G):=Group.ext rfl
  have finite:(H.map ι).FG:=(congrArg property same).mp geo _ rfl
  let _ : Group.FG (H.map ι):=(Group.fg_iff_subgroup_fg _).mpr finite
  let equiv:=H.equivMapOfInjective ι inj
  exact Group.fg_of_surjective (f:=equiv.symm.toMonoidHom) equiv.symm.surjective

theorem free_from_quasiconvex (m:MullerSchupp.CenterGeometry.Marking ev) (ι:K→*G) (inj:Function.Injective ι)
    (tf:∀x:K,IsOfFinOrder x→x=1) (vf:∀v,IsVirtuallyFree (Fix a v))
    (all:∀v,∃P,SetConvex (wordDistance m) (ι '' (Fix a v:Set K)) P) : ∀v,IsFreeGroup (Fix a v) := by
  intro v
  obtain ⟨P,conv⟩:=all v
  let _ : Group.FG (Fix a v):=fg_of_convex_image m ι inj _ P conv
  have nt (x:Fix a v) (finite:IsOfFinOrder x):x=1:=by
    obtain ⟨n,pos,eq⟩:=finite.exists_pow_eq_one
    exact Subtype.ext (tf x (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩))
  exact free_of_virtually_free nt ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp (vf v))

#print axioms free_from_quasiconvex
end WellNestedWordProblem.BassSerre.CyclicVertex
