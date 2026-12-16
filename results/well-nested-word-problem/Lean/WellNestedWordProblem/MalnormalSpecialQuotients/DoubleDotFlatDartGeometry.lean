import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatComponentLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedIncidenceConnectivity

/-! The darts of the real flat slice have the transverse carrier
geometry, and all darts between the same two components are joined. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X) (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev baseKind (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := u.val.face.val.isRight

private abbrev DartAt
    (b : BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z)
    (c : RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :=
  Dart (classify (baseKind Z)) b c

variable {b : BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z}
variable {c : RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z}

private abbrev blackLabel (b : BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :=
  blackFlatLabels Z sy ir b

private abbrev redLabel (c : RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :=
  redFlatLabels Z sy ir e P p loops_at reach c

private def lowerOfDart (d : DartAt Z b c) : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z :=
  ⟨d.val.1.val,by
    intro red
    have kind : classify (baseKind Z) d.val.1.val = .inl b := d.val.1.property
    rw [red_kind (baseKind Z) red] at kind
    cases kind⟩

private def upperOfDart (d : DartAt Z b c) : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z :=
  ⟨d.val.2.val,by
    by_contra black
    have kind : classify (baseKind Z) d.val.2.val = .inr c := d.val.2.property
    rw [black_kind (baseKind Z) black] at kind
    cases kind⟩

omit [Fintype L] [Finite V] [∀ i,Finite (Z i).W] in
private theorem lower_class_eq (d : DartAt Z b c) :
    classOf (lowerOfDart Z d).val (lowerOfDart Z d).property = b := by
  have kind : classify (baseKind Z) (lowerOfDart Z d).val = .inl b := d.val.1.property
  exact Sum.inl.inj ((black_kind (baseKind Z) (lowerOfDart Z d).property).symm.trans kind)

omit [Fintype L] [Finite V] [∀ i,Finite (Z i).W] in
private theorem upper_class_eq (d : DartAt Z b c) :
    classOf (upperOfDart Z d).val (upperOfDart Z d).property = c := by
  have kind : classify (baseKind Z) (upperOfDart Z d).val = .inr c := d.val.2.property
  exact Sum.inr.inj ((red_kind (baseKind Z) (upperOfDart Z d).property).symm.trans kind)

/-- The transverse coordinate description of an actual flat dart. -/
def mixedOfDart (d : DartAt Z b c) :
    MixedWallIncidence e P Z p (blackLabel Z sy ir b) (redLabel Z e P p sy ir loops_at reach c) := by
  let low := lowerOfDart Z d
  let high := upperOfDart Z d
  have c_label : flatPeripheralLabel Z e P p loops_at reach high =
      redLabel Z e P p sy ir loops_at reach c :=
    congrArg (redFlatLabels Z sy ir e P p loops_at reach) (upper_class_eq Z d)
  let entry (c : Coset P) : Prop := ∃ R : RedCube (Z c.label),
    high.val.val.face = originalRed Z c.label R ∧
      Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) high.val.val)
  have here : entry (flatPeripheralLabel Z e P p loops_at reach high) :=
    flat_peripheral_label_spec Z e P p loops_at reach high
  have located := (congrArg entry c_label).mp here
  exact ⟨toWall Z low,located.choose,low.val.val,high.val.val,to_wall_face Z low,located.choose_spec.1,
    to_wall_projection Z low,congrArg (blackFlatLabels Z sy ir) (lower_class_eq Z d),
    located.choose_spec.2,d.property⟩

/-- The geometric data of a mixed incidence realizes the actual
dart between the specified components. -/
def dartOfMixed
    (d : MixedWallIncidence e P Z p (blackLabel Z sy ir b) (redLabel Z e P p sy ir loops_at reach c)) :
    DartAt Z b c := by
  have flat : isFlatCommonFace (D := D) (t := t) (a := a) Z d.lower.face := by
    obtain ⟨u,_,shape,at_u⟩ := augmented_black_of_flat Z d.wall
    rwa [shape,←d.lower_face] at at_u
  let low : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z :=
    ⟨⟨d.lower,flat⟩,by
      change ¬ d.lower.face.val.isRight
      rw [d.lower_face]
      exact Bool.false_ne_true⟩
  let c' := redLabel Z e P p sy ir loops_at reach c
  let r : RedElevation e P Z p c' := ⟨d.upper,d.peripheral,d.upper_face,d.redLabel⟩
  let high : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z := redFlatOfElevation e P Z p c' r
  have black_eq : toWall Z low = d.wall := Subtype.ext (Subtype.ext
    ((to_wall_projection Z low).symm.trans d.lower_projection))
  have low_label : classOf low.val low.property = b := by
    apply black_flat_labels_injective Z sy ir
    change Cube.edgeLabel o a (toWall Z low) = blackLabel Z sy ir b
    rw [black_eq]
    exact d.wall_label
  have high_label : classOf high.val high.property = c := by
    apply red_flat_labels_injective Z sy ir e P p loops_at reach
    change flatPeripheralLabel Z e P p loops_at reach high = c'
    exact ((red_flat_covered e P Z p loops_at reach high).choose_spec.2 c' r.property).symm
  refine ⟨(⟨low.val,?_⟩,⟨high.val,?_⟩),d.attaches⟩
  · exact (black_kind (baseKind Z) low.property).trans (congrArg Sum.inl low_label)
  · exact (red_kind (baseKind Z) high.property).trans (congrArg Sum.inr high_label)

theorem dart_from_mixed_roundtrip (d : DartAt Z b c) :
    dartOfMixed Z e P p sy ir loops_at reach (mixedOfDart Z e P p sy ir loops_at reach d) = d := by
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (Subtype.ext rfl))

include e P p sy ir loops_at reach in
/-- The actual darts between two components of the flat slice
are joined by lifted incidences. -/
theorem actual_flat_darts_connected (d d' : DartAt Z b c) :
    Relation.EqvGen (fun x y : DartAt Z b c => x ≤ y) d d' := by
  let f (k : DartAt Z b c) := mixedOfDart Z e P p sy ir loops_at reach k
  let g := dartOfMixed (D := D) (t := t) (a := a) Z e P p sy ir loops_at reach (b := b) (c := c)
  have path := MixedWallIncidence.connected_between_labels sy ir (f d) (f d')
  have actual {u v} (p : Relation.EqvGen MixedWallIncidence.below u v) :
      Relation.EqvGen (fun x y : DartAt Z b c => x ≤ y) (g u) (g v) := by
    induction p with
    | rel _ _ h => exact .rel _ _ h
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  have read := actual path
  change Relation.EqvGen (fun x y : DartAt Z b c => x ≤ y)
    (dartOfMixed Z e P p sy ir loops_at reach (mixedOfDart Z e P p sy ir loops_at reach d))
    (dartOfMixed Z e P p sy ir loops_at reach (mixedOfDart Z e P p sy ir loops_at reach d')) at read
  rwa [dart_from_mixed_roundtrip,dart_from_mixed_roundtrip] at read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_flat_darts_connected
