import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRealizedStage
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedSubfaces

/-! Each colour of a whole flattened stage has its actual lifted
cubical coordinates. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X}

abbrev flatStageRed (u : FlatStageLift (D := D) (t := t) (o := o) Z) : Prop :=
  u.val.face.val.isRight

abbrev BlackStageLift :=
  {u : FlatStageLift (D := D) (t := t) (o := o) Z // ¬flatStageRed Z u}

abbrev RedStageLift :=
  {u : FlatStageLift (D := D) (t := t) (o := o) Z // flatStageRed Z u}

private theorem flat_black_stage (u : BlackStageLift (D := D) (t := t) (o := o) Z) :
    Disjoint (blackProjection Z (o,0) u.val.val).face.axes D ∧
      ∀ j ∈ D,(blackProjection Z (o,0) u.val.val).face.sheet j = t j := by
  obtain ⟨⟨c,fit⟩,fixed,placed⟩ := u.val.property
  rcases c with B|R
  · have face : u.val.val.face = original (t := 0) Z B := Subtype.ext placed.symm
    have shadow : (blackProjection Z (o,0) u.val.val).face = B := congrArg (project Z) face
    rw [shadow]
    refine ⟨fixed,?_⟩
    obtain ⟨s,sub,phase⟩ := fit
    intro j hj
    have off : j ∉ s := fun h => Finset.disjoint_left.mp (show Disjoint B.axes D from fixed) (sub h) hj
    simpa only [Cube.corner,Pi.add_apply,bits,off,ite_false,add_zero] using phase j hj
  · exact (u.property (by change u.val.val.face.val.isRight; rw [←placed]; rfl)).elim

def toFlatStageBlack (u : BlackStageLift (D := D) (t := t) (o := o) Z) : Cube.FlatSite (o,0) D t :=
  ⟨blackProjection Z (o,0) u.val.val,flat_black_stage Z u⟩

theorem flat_stage_black_shape (u : BlackStageLift (D := D) (t := t) (o := o) Z) :
    u.val.val.face = original (t := 0) Z (toFlatStageBlack Z u).val.face := by
  apply Subtype.ext
  rcases state : u.val.val.face.val with C | r
  · have shape : u.val.val.face = original (t := 0) Z C := Subtype.ext state
    have projection : (toFlatStageBlack Z u).val.face = C := congrArg (project Z) shape
    exact congrArg Sum.inl projection.symm
  · exact (u.property (by change u.val.val.face.val.isRight; rw [state]; rfl)).elim

private theorem unproject_black_stage (u : Cube.FlatSite (X := X) (o,0) D t) :
    ∃ v : AugmentedSite Z (o,0),
      blackProjection Z (o,0) v = u.val ∧
        v.face = original (t := 0) Z u.val.face ∧ isFlatStageFace (D := D) (t := t) Z v.face := by
  let C := u.val.face
  obtain ⟨v,shape,read⟩ := augmented_site_of_projection Z (o,0) (original (t := 0) Z C) u.val rfl
  refine ⟨v,read,shape,?_⟩
  rw [shape]
  have fits : Cell.allowed Z D t (.inl C) := by
    refine ⟨∅,Finset.empty_subset _,fun j hj => ?_⟩
    change (C.sheet + bits X ∅) j = t j
    rw [bits_empty,add_zero]
    exact u.property.2 j hj
  exact ⟨⟨.inl C,fits⟩,u.property.1,rfl⟩

def fromFlatStageBlack (u : Cube.FlatSite (X := X) (o,0) D t) :
    BlackStageLift (D := D) (t := t) (o := o) Z := by
  let f := unproject_black_stage Z u
  refine ⟨⟨f.choose,f.choose_spec.2.2⟩,?_⟩
  change ¬f.choose.face.val.isRight
  rw [f.choose_spec.2.1]
  exact Bool.false_ne_true

theorem flat_stage_black_projection_roundtrip (u : Cube.FlatSite (X := X) (o,0) D t) :
    toFlatStageBlack Z (fromFlatStageBlack Z u) = u := by
  exact Subtype.ext (unproject_black_stage Z u).choose_spec.1

variable [Fintype L] [Finite V]

/-- The actual lifted black face order identifies with the
flat part of the cover on the specified sheet. -/
def flatStageBlackOrderIso (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) :
    BlackStageLift (D := D) (t := t) (o := o) Z ≃o Cube.FlatSite (X := X) (o,0) D t where
  toFun := toFlatStageBlack Z
  invFun := fromFlatStageBlack Z
  left_inv u := by
    let v := fromFlatStageBlack Z (toFlatStageBlack Z u)
    have proj : blackProjection Z (o,0) v.val.val = blackProjection Z (o,0) u.val.val :=
      congrArg Subtype.val (flat_stage_black_projection_roundtrip Z (toFlatStageBlack Z u))
    have same : (toFlatStageBlack Z v).val.face = (toFlatStageBlack Z u).val.face :=
      congrArg (fun g : Site (Cube.Foot (X := X) (o,0)) => g.face) proj
    have shape := (flat_stage_black_shape Z v).trans ((congrArg (original (t := 0) Z) same).trans
      (flat_stage_black_shape Z u).symm)
    exact Subtype.ext (Subtype.ext
      (augmented_site_eq_of_face_coordinate Z (o,0) sy ir shape (congrArg Cube.coordinate proj)))
  right_inv := flat_stage_black_projection_roundtrip Z
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      apply augmented_le_of_projected_le Z (o,0) sy ir
      · show u.val.val.face ≤ v.val.val.face
        rw [flat_stage_black_shape Z u,flat_stage_black_shape Z v]
        exact Cell.Face.black (show (toFlatStageBlack Z u).val ≤ (toFlatStageBlack Z v).val from h).choose
      · exact h
    · intro h
      exact projection_monotone Z (o,0) h

omit [Fintype L] [Finite V] in
theorem flat_stage_red_shape (u : RedStageLift (D := D) (t := t) (o := o) Z) :
    ∃ i : I,∃ R : RedCube (Z i), u.val.val.face = originalRed Z i R := by
  rcases state : u.val.val.face.val with B|⟨i,R⟩
  · have no : (Sum.inl B : Cell Z).isRight := state ▸ u.property
    exact (Bool.false_ne_true no).elim
  · exact ⟨i,R,Subtype.ext state⟩

variable {G : Type} [GroupLaw G] (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)

omit [Fintype L] [Finite V] in
def fromFlatStageElevation (c : Coset P) (u : RedElevation e P Z p c) :
    RedStageLift (D := D) (t := t) (o := o) Z := by
  refine ⟨⟨u.val,?_⟩,?_⟩
  · obtain ⟨R,shape,_⟩ := u.property
    rw [shape]
    exact ⟨⟨.inr ⟨c.label,R⟩,trivial⟩,trivial,rfl⟩
  · obtain ⟨R,shape,_⟩ := u.property
    change u.val.face.val.isRight
    rw [shape]
    rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flatStageBlackOrderIso
