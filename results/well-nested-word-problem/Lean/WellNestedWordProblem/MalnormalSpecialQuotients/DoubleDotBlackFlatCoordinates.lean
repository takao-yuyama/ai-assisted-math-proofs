import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatBlackLifts
import WellNestedWordProblem.MalnormalSpecialQuotients.BinaryFaceComponents

/-! The actual black part of the lifted flat slice is order
isomorphic to the physical black wall face order. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)

abbrev FlatLift :=
  Slice (isFlatCommonFace (D := D) (t := t) (a := a) Z) (AugmentedFoot Z (o,0))

abbrev BlackFlatLift :=
  {s : FlatLift (D := D) (t := t) (a := a) (o := o) Z // ¬ s.val.face.val.isRight}

/-- The projection of an actual black cell into the lifted wall order. -/
def toWall (u : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z) : Cube.WallSite (D := D) (t := t) o a :=
  (flat_black_of_augmented Z u.val.val u.val.property u.property).choose

omit [Fintype L] [Finite V] in
theorem to_wall_projection (u : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    blackProjection Z (o,0) u.val.val = (toWall Z u).val.val :=
  (flat_black_of_augmented Z u.val.val u.val.property u.property).choose_spec.1.1

omit [Fintype L] [Finite V] in
theorem to_wall_face (u : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    u.val.val.face = original (t := 0) Z (toWall Z u).val.val.face :=
  (flat_black_of_augmented Z u.val.val u.val.property u.property).choose_spec.1.2

/-- Every lifted wall cube occurs as an actual black face of
the lifted flat slice. -/
def fromWall (s : Cube.WallSite (D := D) (t := t) o a) : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z :=
  let h := augmented_black_of_flat Z s
  ⟨⟨h.choose,h.choose_spec.2.2⟩,by rw [h.choose_spec.2.1]; exact Bool.false_ne_true⟩

omit [Fintype L] [Finite V] in
theorem from_wall_projection (s : Cube.WallSite (D := D) (t := t) o a) :
    blackProjection Z (o,0) (fromWall Z s).val.val = s.val.val :=
  (augmented_black_of_flat Z s).choose_spec.1

omit [Fintype L] [Finite V] in
theorem from_wall_face (s : Cube.WallSite (D := D) (t := t) o a) :
    (fromWall Z s).val.val.face = original (t := 0) Z s.val.val.face :=
  (augmented_black_of_flat Z s).choose_spec.2.1

/-- The black monochromatic order of the flat slice uses the actual
wall face order, including all its lifted incidences. -/
def blackFlatOrderIso (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) :
    BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z ≃o Cube.WallSite (D := D) (t := t) o a where
  toFun := toWall Z
  invFun := fromWall Z
  left_inv u := by
    have base := to_wall_projection Z u
    have pos := (from_wall_projection Z (toWall Z u)).trans base.symm
    have face := (from_wall_face Z (toWall Z u)).trans (to_wall_face Z u).symm
    exact Subtype.ext (Subtype.ext
      (augmented_site_eq_of_face_coordinate Z (o,0) sy ir face (congrArg Cube.coordinate pos)))
  right_inv s := Subtype.ext (Subtype.ext
    ((to_wall_projection Z (fromWall Z s)).symm.trans (from_wall_projection Z s)))
  map_rel_iff' := by
    intro u v
    exact (flat_black_le Z sy ir u.val.val v.val.val (toWall Z u) (toWall Z v)
      (to_wall_face Z u) (to_wall_face Z v) (to_wall_projection Z u) (to_wall_projection Z v)).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.blackFlatOrderIso
