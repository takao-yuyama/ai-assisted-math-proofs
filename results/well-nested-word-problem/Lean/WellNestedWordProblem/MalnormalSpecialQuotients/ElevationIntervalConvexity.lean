import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationConvex
import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralElevationsAction

/-! Translated peripheral cores contain every interval vertex,
which is the convexity needed by the developed gate construction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G I : Type} [GroupLaw G] {seeds : List (Set G)}

theorem elevation_interval_convex (P : I→Subgroup G) (o : V seeds)
    (conn : ∀ g : G,(dualGraph seeds).Reachable o (translateChoice g o))
    (R : I→ℕ) (c : Coset P) :
    GateBridge.Convex (regionDistance o) (elevation P o R c) := by
  intro x hx y hy m between
  obtain ⟨p,hp,px⟩ := hx
  obtain ⟨q,hq,qy⟩ := hy
  let g := c.coset.out
  let m' := regionMove o conn g⁻¹ m
  have showX : regionMove o conn g⁻¹ x=p := by
    apply Subtype.ext
    change translateChoice g⁻¹ x.val=p.val
    rw [←px,translateChoice_mul,inv_mul_cancel,translateChoice_one]
  have showY : regionMove o conn g⁻¹ y=q := by
    apply Subtype.ext
    change translateChoice g⁻¹ y.val=q.val
    rw [←qy,translateChoice_mul,inv_mul_cancel,translateChoice_one]
  have eq : (regionDistance o).d p m'+(regionDistance o).d m' q=(regionDistance o).d p q := by
    rw [←showX,←showY]
    dsimp only [m']
    simpa only [move_distance] using between
  have atM : contains (chunk (P c.label) o (R c.label)) m'.val :=
    convex hp hq ⟨p.property.symm.trans m'.property,m'.property.symm.trans q.property,eq⟩
  refine ⟨m',atM,?_⟩
  change translateChoice g (translateChoice g⁻¹ m.val)=m.val
  rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Hull.elevation_interval_convex
