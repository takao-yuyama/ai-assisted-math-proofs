import WellNestedWordProblem.MalnormalSpecialQuotients.FramedPeripheralCollars
import WellNestedWordProblem.CubicalGeometry.TaggedCosets

/-! A framed peripheral coset has a representative in the
original group slice. The resulting correspondence preserves
the action of the original vertex group on its incident cosets. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q I : Type} [GroupLaw G] [Group Q]
variable (H : Subgroup G)

def framedPeripheralCosetEquiv : G⧸H≃(G×Q)⧸framedPeripheral (Q:=Q) H where
  toFun := Quotient.map (fun g : G=>(g,1)) (by
    intro x y h
    have inH : x⁻¹*y∈H := QuotientGroup.leftRel_apply.mp h
    exact QuotientGroup.leftRel_apply.mpr inH)
  invFun := Quotient.map Prod.fst (by
    intro x y h
    have inFrame : x⁻¹*y∈framedPeripheral (Q:=Q) H := QuotientGroup.leftRel_apply.mp h
    exact QuotientGroup.leftRel_apply.mpr inFrame)
  left_inv := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    rfl
  right_inv := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact QuotientGroup.eq.mpr (by
      change x.1⁻¹*x.1∈H
      rw [inv_mul_cancel]
      exact H.one_mem)

theorem framed_peripheral_coset_equiv_natural (g : G) (c : G⧸H) :
    framedPeripheralCosetEquiv (Q:=Q) H (g • c)=
    ((g,1) : G×Q) • framedPeripheralCosetEquiv (Q:=Q) H c := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective c
  change (QuotientGroup.mk (g*x,1) : (G×Q)⧸framedPeripheral H)=QuotientGroup.mk (g*x,1*1)
  rw [mul_one]

def framedCarrierCoordinates (P : I→Subgroup G) : Coset P≃Coset (fun i=>framedPeripheral (Q:=Q) (P i)) where
  toFun c := ⟨c.label,framedPeripheralCosetEquiv (P c.label) c.coset⟩
  invFun c := ⟨c.label,(framedPeripheralCosetEquiv (P c.label)).symm c.coset⟩
  left_inv c := congrArg (Coset.mk c.label) ((framedPeripheralCosetEquiv (P c.label)).symm_apply_apply c.coset)
  right_inv c := congrArg (Coset.mk c.label) ((framedPeripheralCosetEquiv (P c.label)).apply_symm_apply c.coset)

theorem framed_carrier_coordinates_natural (P : I→Subgroup G) (g : G) (c : Coset P) :
    framedCarrierCoordinates (Q:=Q) P (g • c)=((g,1) : G×Q) • framedCarrierCoordinates (Q:=Q) P c :=
  congrArg (Coset.mk c.label) (framed_peripheral_coset_equiv_natural (P c.label) g c.coset)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.framed_carrier_coordinates_natural
