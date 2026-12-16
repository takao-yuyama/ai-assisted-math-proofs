import WNGeometryPeripheralEnlargement
import WNFreeIndex
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-! The intersection of quasiconvex subgroups is quasiconvex.
Finite-index intersection with a virtually free subgroup forces
virtual freeness of the entire other subgroup. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

theorem intersection {G T:Type} [GroupLaw G] {ev:T→G} (m:Marking ev) (H K:Subgroup G) {P Q:Nat}
    (hs:IsQuasiconvex m H P) (ks:IsQuasiconvex m K Q) : ∃R,IsQuasiconvex m (H⊓K) R := by
  obtain ⟨R,bound⟩ := coarse_intersection m H K P Q
  refine ⟨R,?_⟩
  intro a h0 h1 i hi
  obtain ⟨h,hh,dh⟩ := hs a h0.1 h1.1 i hi
  obtain ⟨k,hk,dk⟩ := ks a h0.2 h1.2 i hi
  exact bound (a.v i) h k hh hk dh dk

section Free
attribute [local instance] WNPlane.projectInstance
variable {X Y:Type} [Group X] [Group Y]

theorem free_under_embedding (e:X→*Y) (inj:Function.Injective e) (f:MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree Y) :
    MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree X := by
  obtain ⟨H,index,free⟩ := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup Y).mp f
  let K := H.comap e
  let lift : K→*H := e.subgroupComap H
  have good : Function.Injective lift := e.subgroupComap_injective H inj
  have equiv := MonoidHom.ofInjective good
  have _ : IsFreeGroup K := IsFreeGroup.ofMulEquiv equiv.symm
  exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup X).mpr ⟨K,inferInstance,inferInstance⟩

theorem finite_index_intersection (H V:Subgroup X) (fre:FreeSub H) [(H.subgroupOf V).FiniteIndex] :
    FreeSub V := by
  let D := H.subgroupOf V
  let into : D→*H := {
    toFun := fun x=>⟨x.val.val,x.property⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  have inj : Function.Injective into := fun a b e=>Subtype.ext (Subtype.ext (congrArg (fun y:H=>y.val) e))
  exact WNPlane.finite_index_extension D (free_under_embedding into inj fre)
end Free

#print axioms intersection
#print axioms finite_index_intersection
end WellNestedWordProblem.Geometry.Quasiconvex
