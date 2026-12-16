import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedRedCorners
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedVertices

/-! The initial corner of any lifted red cube is a canonical red
vertex of the same developed peripheral elevation. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- The physical initial site of any augmented lifted cube. -/
def augmentedOrigin (u : AugmentedSite Z (o,0)) : sites X o :=
  ⟨siteCoordinate Z (o,0) u,((blackProjection Z (o,0) u).face.corner ∅).1,
    DoubleDot.forget X (Cube.coordinate_path (blackProjection Z (o,0) u))⟩

omit [Fintype L] [∀ i,Finite (Z i).W] in
/-- The initial corner of the geometric shadow is the actual
projection and sheet of the developed coordinate. -/
theorem augmented_origin_projection (u : AugmentedSite Z (o,0)) :
    (blackProjection Z (o,0) u).face.corner ∅ =
      (proj X o (augmentedOrigin Z u),CutLocal.sheet X o (augmentedOrigin Z u)) :=
  path_end_unique (cover X) (Cube.coordinate_path (blackProjection Z (o,0) u))
    (CutLocal.lifted X o (augmentedOrigin Z u))

/-- In a fixed red elevation the canonical vertex over the
coordinate of a red cube lies below the red cube. -/
theorem red_anchor_below (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (R : RedCube (Z c.label)) (u : AugmentedSite Z (o,0))
    (shape : u.face = originalRed Z c.label R)
    (tag : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) u)) :
    ∃ v : AugmentedSite Z (o,0),
      IsPeripheralVertex e P Z p c (augmentedOrigin Z u) v ∧ v ≤ u := by
  let x := augmentedOrigin Z u
  have project_eq : (blackProjection Z (o,0) u).face = R.base := congrArg (project Z) shape
  have corner : R.base.corner ∅ = (proj X o x,CutLocal.sheet X o x) :=
    (congrArg (fun C : Cube X => C.corner ∅) project_eq).symm.trans (augmented_origin_projection Z u)
  have red_corner : R.corner ∅ = (R.point ∅,CutLocal.sheet X o x) :=
    Prod.ext rfl (congrArg (fun z : Sheets X => z.2) corner)
  obtain ⟨v,v_face,le,pos,v_tag⟩ :=
    red_corner_lift e P Z p sy ir c R u shape tag ∅ (Finset.empty_subset _)
  rw [red_corner] at v_face v_tag
  have position : siteCoordinate Z (o,0) v = x.val := by
    change siteCoordinate Z (o,0) v = siteCoordinate Z (o,0) u
    simpa only [Cube.product_empty,mul_one] using pos
  have v_origin := (show siteCoordinate Z (o,0) v = x.val from position) ▸ v_tag
  exact ⟨v,⟨R.point ∅,v_face,position,v_origin⟩,le⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_anchor_below
