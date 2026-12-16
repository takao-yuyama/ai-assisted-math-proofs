import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedContactRecognition

/-! A face of a lifted peripheral cube has a unique lift at the
coordinate specified by the reading of its face incidence. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- A designated red face lifts below the prescribed red cube
and retains its peripheral label. -/
theorem red_face_lift (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (A B : RedCube (Z c.label)) (u : AugmentedSite Z (o,0))
    (shape : u.face = originalRed Z c.label B)
    (tag : Cube.AtPeripheralOrigin e P Z p c B (siteCoordinate Z (o,0) u))
    (f : RedCube.Face A B) :
    ∃! v : AugmentedSite Z (o,0),
      v.face = originalRed Z c.label A ∧
        v ≤ u ∧ siteCoordinate Z (o,0) v = siteCoordinate Z (o,0) u * Cube.word (Cube.incidence f.base) ∧
        Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) v) := by
  let read := Cube.word (Cube.incidence f.base)
  have shadow : (blackProjection Z (o,0) u).face = B.base := congrArg (project Z) shape
  have start : Path (cover X) (o,0) (siteCoordinate Z (o,0) u) (B.base.corner ∅) :=
    (congrArg (fun C : Cube X => C.corner ∅) shadow) ▸ Cube.coordinate_path (blackProjection Z (o,0) u)
  have tail : Path (cover X) (B.base.corner ∅) read (A.base.corner ∅) :=
    Cube.realized (Cube.incidence f.base)
  obtain ⟨g,base,loc⟩ := Cube.site_for_coordinate A.base (start.append tail)
  obtain ⟨v,v_face,v_proj⟩ := augmented_site_of_projection Z (o,0) (originalRed Z c.label A) g base.symm
  have coord : siteCoordinate Z (o,0) v = siteCoordinate Z (o,0) u * read := by
    change Cube.coordinate (blackProjection Z (o,0) v) = _
    rw [v_proj,loc]
  have face : v.face ≤ u.face := by
    rw [v_face,shape]
    exact Cell.Face.red c.label f
  have related : v ≤ u := by
    apply (augmented_le_iff_coordinates Z (o,0) sy ir v u).mpr
    refine ⟨face,?_⟩
    rw [projected_red_read Z v_face shape face f]
    change siteCoordinate Z (o,0) u = siteCoordinate Z (o,0) v * read⁻¹
    rw [coord,mul_inv_cancel_right]
  refine ⟨v,⟨v_face,related,coord,?_⟩,?_⟩
  · exact (red_elevation_of_le e P Z p sy ir c v u v_face shape related).mpr tag
  · rintro w ⟨w_face,_,w_coord,_⟩
    exact augmented_site_eq_of_face_coordinate Z (o,0) sy ir (w_face.trans v_face.symm) (w_coord.trans coord.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_face_lift
