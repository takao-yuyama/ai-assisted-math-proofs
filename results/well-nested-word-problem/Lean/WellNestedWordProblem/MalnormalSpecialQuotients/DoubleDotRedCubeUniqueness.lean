import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedFacePaths
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedVertices
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalPathUniqueness

/-! The initial vertex determines a red cube over a given black
cube. In a specified peripheral elevation this initial vertex
is determined by the developed Artin coordinate. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {P : Peripheral X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedCubeUniqueness : DecidableEq (Hyperplane X) := Classical.decEq _

private theorem red_cube_eq_of_data {A B : RedCube P} (base : A.base = B.base)
    (point : A.point = B.point) : A = B := by
  rcases A with ⟨base₁,point₁,support₁,projects₁,edges₁⟩
  rcases B with ⟨base₂,point₂,support₂,projects₂,edges₂⟩
  change base₁ = base₂ at base
  change point₁ = point₂ at point
  subst base₂
  subst point₂
  rfl

theorem eq_of_base_and_initial {A B : RedCube P} (base : A.base = B.base)
    (initial : A.point ∅ = B.point ∅) : A = B := by
  apply red_cube_eq_of_data base
  funext s
  let offset := s ∩ A.base.axes
  have axes := congrArg Cube.axes base
  have in_A : offset ⊆ A.base.axes := Finset.inter_subset_right
  have in_B : offset ⊆ B.base.axes := fun _ h => axes ▸ in_A h
  have read : A.base.product offset in_A = B.base.product offset in_B := rfl
  have path : Path P.Y (A.point ∅) (A.base.product offset in_A) (B.point offset) :=
    initial.symm ▸ read.symm ▸ path_in_cube B offset in_B
  have same := path_end_unique P.Y (path_in_cube A offset in_A) path
  have from_B : B.point offset = B.point s := by simpa only [offset,axes] using B.support s
  exact (A.support s).symm.trans (same.trans from_B)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

variable {G L V I : Type} [GroupLaw G] [Finite L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

omit [∀ i,Finite (Z i).W] in
/-- Projection to the black cube and its developed coordinate
separate all red lifts in a fixed red elevation. -/
theorem red_site_eq_of_elevation (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (A B : RedCube (Z c.label)) (u v : AugmentedSite Z (o,0))
    (shape_u : u.face = originalRed Z c.label A) (shape_v : v.face = originalRed Z c.label B)
    (same : blackProjection Z (o,0) u = blackProjection Z (o,0) v)
    (red_u : Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) u))
    (red_v : Cube.AtPeripheralOrigin e P Z p c B (siteCoordinate Z (o,0) v)) : u = v := by
  have shadow_u : (blackProjection Z (o,0) u).face = A.base := congrArg (project Z) shape_u
  have shadow_v : (blackProjection Z (o,0) v).face = B.base := congrArg (project Z) shape_v
  have base : A.base = B.base := shadow_u.symm.trans
    ((congrArg (fun q : Site (Cube.Foot (o,0)) => q.face) same).trans shadow_v)
  have read : siteCoordinate Z (o,0) u = siteCoordinate Z (o,0) v := congrArg Cube.coordinate same
  have origin := Cube.red_origin_point_eq e P Z p c red_u (read.symm ▸ red_v)
  have eq := RedCube.eq_of_base_and_initial base origin
  exact augmented_site_eq_of_face_coordinate Z (o,0) sy ir
    (shape_u.trans ((congrArg (originalRed Z c.label) eq).trans shape_v.symm)) read

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_site_eq_of_elevation
