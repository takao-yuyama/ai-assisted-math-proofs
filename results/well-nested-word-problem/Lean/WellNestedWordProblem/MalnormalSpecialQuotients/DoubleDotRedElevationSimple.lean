import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSupportedSimpleConnectivity
import WellNestedWordProblem.MalnormalSpecialQuotients.FaceContraction

/-! The actual red elevation is simply connected by its
identification with the convex supported cube order. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

open CategoryTheory
noncomputable section

variable {C D : Type} [Preorder C] [Preorder D]

/-- Simple connectivity descends through an order isomorphism. -/
theorem simple_of_order_iso (φ : C ≃o D)
    (simple : ∀ root : FreeGroupoid D, Subsingleton (End root)) (root : FreeGroupoid C) :
    Subsingleton (End root) := by
  let eq := WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths.twoMaps φ.monotone.functor φ.symm.monotone.functor
    (fun x => le_of_eq (φ.symm_apply_apply x)) (fun y => le_of_eq (φ.apply_symm_apply y))
  have unique := simple (eq.functor.obj root)
  exact ⟨fun p q => eq.fullyFaithfulFunctor.map_injective (unique.elim _ _)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- The lifted red face group at any basepoint in a peripheral
elevation is trivial. -/
theorem red_elevation_simple (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P)
    (root : FreeGroupoid (RedElevation e P Z p c)) : Subsingleton (End root) := by
  have within : Cube.peripheralCoordinates o e P Z p c ⊆ sites X o := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  exact simple_of_order_iso (redSupportedOrderIso e P Z p sy ir c)
    (SupportedCubes.simple_of_convex within sy ir (Cube.peripheral_coordinates_convex o e P Z p c)) root

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_elevation_simple
