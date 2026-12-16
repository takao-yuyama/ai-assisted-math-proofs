import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedEdgeReduction
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedVertexEdges
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedFacePaths
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotContactConvexity

/-! An actual mixed incidence on the wall yields a transverse
contact in the specified red elevation. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotMixedContactRecognition : DecidableEq (Hyperplane X) := Classical.decEq _

/-- Two comparable red lifts are in exactly the same peripheral
elevations. -/
theorem red_elevation_of_le (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) {A B : RedCube (Z c.label)} (u v : AugmentedSite Z (o,0))
    (shape_u : u.face = originalRed Z c.label A) (shape_v : v.face = originalRed Z c.label B)
    (h : u ≤ v) :
    Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) u) ↔
      Cube.AtPeripheralOrigin e P Z p c B (siteCoordinate Z (o,0) v) := by
  obtain ⟨raw,read⟩ := (augmented_le_iff_coordinates Z (o,0) sy ir u v).mp h
  have cell : Cell.Face Z (.inr ⟨c.label,A⟩) (.inr ⟨c.label,B⟩) := by
    rw [shape_u,shape_v] at raw
    exact raw
  let sub := EndCells.red_face Z cell
  rw [projected_red_read Z shape_u shape_v raw sub] at read
  apply Cube.red_origin_of_lifted_face e P Z p c sub
  rw [read,inv_mul_cancel_right]

omit [Fintype L] [Finite V] in
/-- Every corner reached within an actual red cube belongs to
the same developed peripheral support. -/
theorem red_corner_in_support (c : Coset P) (R : RedCube (Z c.label)) {x : Artin E}
    (at_x : Cube.AtPeripheralOrigin e P Z p c R x)
    (s : Finset (Hyperplane X)) (inside : s ⊆ R.base.axes) (y : sites X o)
    (read : y.val = x*R.base.product s inside) : y ∈ peripheralSupport X o e P Z p c := by
  obtain ⟨v,point,coord⟩ := at_x
  have path := reaches (Z c.label).Y (p c.label) v
  rw [point] at path
  refine ⟨⟨v.val*R.base.product s inside,R.point s,path.append (R.path_in_cube s inside)⟩,?_⟩
  change peripheralStart X o e p c * (v.val*R.base.product s inside) = y.val
  rw [←mul_assoc,coord,read]

/-- The two labels of a lifted mixed wall incidence are adjacent
in the transverse contact graph. -/
theorem mixed_origin_in_contact (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (u v : AugmentedSite Z (o,0)) (k : Cube.WallSite (D := D) (t := t) o a) (c : Coset P)
    (R : RedCube (Z c.label))
    (black : u.face = original (t := 0) Z k.val.val.face)
    (red : v.face = originalRed Z c.label R)
    (shadow : blackProjection Z (o,0) u = k.val.val) (h : u ≤ v)
    (tag : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) v)) :
    (Cube.physicalSite o k.val).val ∈ Cube.contactOrigins o a e P Z p (Cube.edgeLabel o a k) c := by
  obtain ⟨m,S,u',v',_,_,_,read,_,v_face,_,v_shadow,_,_,lower⟩ :=
    mixed_incidence_reduces Z sy ir k c.label R u v black red shadow h
  have red_at := (red_elevation_of_le e P Z p sy ir c v' v v_face red lower).mpr tag
  let x := Cube.physicalSite o k.val
  have coord : siteCoordinate Z (o,0) v' = x.val := by
    change Cube.coordinate (blackProjection Z (o,0) v') = Cube.coordinate k.val.val
    rw [v_shadow,read]
  have origin : Cube.AtPeripheralOrigin e P Z p c S x.val := coord ▸ red_at
  have here : x ∈ Cube.wallCarrier o k := Cube.wall_carrier_contains_origin o k
  let y := Cube.oppositeVertex k x here
  have same_base : S.base = m.val.val.face :=
    (congrArg (project Z) v_face).symm.trans (congrArg (fun z : Site (Cube.Foot (o,0)) => z.face) v_shadow)
  have keep : a ∈ S.base.axes := same_base.symm ▸ m.property
  let inside : {a} ⊆ S.base.axes := Finset.singleton_subset_iff.mpr keep
  have across : y.val = x.val*S.base.product {a} inside := by
    have prod : S.base.product {a} inside = gen E (color X a) := Finset.noncommProd_singleton ..
    rw [prod]
    rfl
  have at_start : x ∈ peripheralSupport X o e P Z p c := by
    obtain ⟨n,_,at_⟩ := origin
    exact ⟨n,at_⟩
  exact ⟨⟨x,here,rfl⟩,⟨x,at_start,rfl⟩,⟨y,red_corner_in_support e P Z p c S origin {a} inside y across,rfl⟩⟩

/-- The two labels of a lifted mixed incidence are adjacent in
the transverse contact graph. -/
theorem transverse_contact_of_augmented (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (u v : AugmentedSite Z (o,0)) (k : Cube.WallSite (D := D) (t := t) o a) (c : Coset P)
    (R : RedCube (Z c.label))
    (black : u.face = original (t := 0) Z k.val.val.face)
    (red : v.face = originalRed Z c.label R)
    (shadow : blackProjection Z (o,0) u = k.val.val) (h : u ≤ v)
    (tag : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) v)) :
    Cube.transverseContact o a e P Z p (Cube.edgeLabel o a k) c := by
  obtain ⟨⟨x,b,first⟩,⟨x',r,other⟩,⟨y,last,second⟩⟩ :=
    mixed_origin_in_contact e P Z p sy ir u v k c R black red shadow h tag
  have same : x' = x := Subtype.ext (other.trans first.symm)
  exact ⟨x,b,y,second.trans (congrArg (· * gen E (color X a)) first.symm),same ▸ r,last⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.transverse_contact_of_augmented
