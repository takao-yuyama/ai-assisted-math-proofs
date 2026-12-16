import WellNestedWordProblem.CubicalGeometry.FinitePeripheralQuotients
import WNPlaneAbelian

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup

def cyclicClass : GroupProperty:=fun A s=>@Group.IsVirtuallyCyclic A s

theorem cyclic_filling_class : LocalFillingClass cyclicClass:=by
  constructor
  · intro A _ vc
    let _ : Group.IsVirtuallyCyclic A:=vc
    obtain ⟨F,index,free⟩:=(WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup A).mp (WNPlane.virtually_free_of_vc A)
    exact FiniteTorsionCovers.virtually_free F
  · intro A B _ _ e vc
    let _ : Group.IsVirtuallyCyclic A:=vc
    exact Group.IsVirtuallyCyclic.of_surjective e.toMonoidHom e.surjective
  · intro A T J _ _ ev m C hyp H _ vc D _ _
    let _ : Group.IsVirtuallyCyclic H:=vc
    refine ⟨fun _=>FiniteIndexNormalSubgroup.ofSubgroup ⊤,?_⟩
    intro N _ _ _
    unfold cyclicClass
    infer_instance

/-- Any finite set of alternating-product tests survives in a
hyperbolic quotient that makes all given quasiconvex virtually
cyclic subgroups finite. There is no virtual specialness or
residual-finiteness hypothesis on the ambient hyperbolic group. -/
theorem cyclic_peripheral_quotient {I G T:Type} [Fintype I] [GroupLaw G] {ev:T→G}
    (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (H:I→Subgroup G)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (vc:∀i,Group.IsVirtuallyCyclic (H i)) (tests:Finset (Pattern G I)):
    FinitePeripheralQuotient H tests:=
  finite_peripheral_quotient cyclic_filling_class m C hyp H qc vc tests

#print axioms cyclic_peripheral_quotient
end WellNestedWordProblem.CubicalGeometry.Depth
