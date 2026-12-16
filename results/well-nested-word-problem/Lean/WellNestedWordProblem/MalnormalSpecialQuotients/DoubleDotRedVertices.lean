import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedOrigins
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedIncidences

/-! A peripheral elevation has a canonical red vertex over every
developed vertex of its support. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

variable {G L V I : Type} [GroupLaw G]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)

variable [∀ i,Finite (Z i).W]

omit [∀ i,Finite (Z i).W] in
/-- The coordinate and red coset determine the actual red initial
vertex. -/
theorem red_origin_point_eq (c : Coset P) {A B : RedCube (Z c.label)} {x : Artin E}
    (left : AtPeripheralOrigin e P Z p c A x) (right : AtPeripheralOrigin e P Z p c B x) :
    A.point ∅ = B.point ∅ := by
  obtain ⟨u,point_u,read_u⟩ := left
  obtain ⟨v,point_v,read_v⟩ := right
  have eq : u = v := Subtype.ext (mul_left_cancel (read_u.trans read_v.symm))
  exact point_u.symm.trans ((congrArg (proj _ _) eq).trans point_v)

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- A red vertex with the prescribed based coordinate and peripheral
coset. -/
def IsPeripheralVertex (c : Coset P) (x : sites X o) (v : AugmentedSite Z (o,0)) : Prop :=
  ∃ q : (Z c.label).W,
    let R := RedCube.vertex (q,CutLocal.sheet X o x)
    v.face = originalRed Z c.label R ∧
      siteCoordinate Z (o,0) v = x.val ∧ Cube.AtPeripheralOrigin e P Z p c R x.val

/-- A vertex of a peripheral support has exactly one lifted red
vertex in its elevation, with the given coordinate. -/
theorem peripheral_vertex (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (x : sites X o)
    (inside : x ∈ peripheralSupport X o e P Z p c) :
    ∃! v : AugmentedSite Z (o,0), IsPeripheralVertex e P Z p c x v := by
  obtain ⟨u,read⟩ := inside
  let base := (proj X o x,CutLocal.sheet X o x)
  let q := proj (Z c.label).Y (p c.label) u
  let R : RedCube (Z c.label) := RedCube.vertex (q,base.2)
  have coord := Cube.peripheral_support_project e P Z p c x u read
  have position : (Cube.vertex base).corner ∅ = base := Cube.vertex_corner _
  have walk : Path (cover X) (o,0) x.val ((Cube.vertex base).corner ∅) :=
    position.symm ▸ CutLocal.lifted X o x
  obtain ⟨s,face,at_s⟩ := Cube.site_for_coordinate (Cube.vertex base) walk
  have shown : s.face = R.base := face.trans
    (congrArg Cube.vertex (Prod.ext coord.symm rfl))
  obtain ⟨_,v,_,shape,_,shadow,_⟩ := mixed_incidence_at Z (o,0) sy ir s c.label R shown
  have at_v : siteCoordinate Z (o,0) v = x.val := by
    change Cube.coordinate (blackProjection Z (o,0) v) = x.val
    rw [shadow,at_s]
  have color : Cube.AtPeripheralOrigin e P Z p c R x.val := ⟨u,rfl,read⟩
  refine ⟨v,⟨q,shape,at_v,color⟩,?_⟩
  rintro w ⟨q',face',at_w,color'⟩
  have same : q' = q := Cube.red_origin_point_eq e P Z p c color' color
  apply augmented_site_eq_of_face_coordinate Z (o,0) sy ir
  · rw [face',shape,same]
  · exact at_w.trans at_v.symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.peripheral_vertex
