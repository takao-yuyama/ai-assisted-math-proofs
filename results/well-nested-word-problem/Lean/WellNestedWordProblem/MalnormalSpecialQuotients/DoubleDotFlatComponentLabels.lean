import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedFlatCoordinates

/-! Labels of the actual monochromatic components of the lifted
flat common part are injective on both colours. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

private theorem map_eqvgen {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (step : ∀ {x y},r x y → s (f x) (f y)) {x y : A}
    (path : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction path with
  | rel _ _ h => exact .rel _ _ (step h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)

abbrev BlackFlatComponents :=
  Components (fun s : FlatLift (D := D) (t := t) (a := a) (o := o) Z => ¬ s.val.face.val.isRight)

abbrev RedFlatComponents :=
  Components (fun s : FlatLift (D := D) (t := t) (a := a) (o := o) Z => s.val.face.val.isRight)

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

/-- The black component label records its cut component and wall coset. -/
def blackFlatLabels :
    BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z → Cube.EdgeCarrierLabel (D := D) (t := t) o a :=
  Quot.lift (fun x => Cube.edgeLabel o a (toWall Z x)) (by
    intro x y h
    have step := (blackFlatOrderIso Z sy ir).monotone h
    obtain ⟨cut_,link_⟩ := (Cube.wall_component_iff_labels sy ir (toWall Z x) (toWall Z y)).mp
      (.rel _ _ step)
    exact Subtype.ext (Prod.ext cut_ link_))

theorem black_flat_labels_injective :
    Function.Injective (blackFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir) := by
  rintro ⟨x⟩ ⟨y⟩ eq
  have values := congrArg Subtype.val eq
  have path := (Cube.wall_component_iff_labels sy ir (toWall Z x) (toWall Z y)).mpr
    ⟨congrArg Prod.fst values,congrArg Prod.snd values⟩
  let iso := blackFlatOrderIso (D := D) (t := t) (a := a) (o := o) Z sy ir
  have back : Relation.EqvGen (fun f g : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z => f.val ≤ g.val)
      (iso.symm (iso x)) (iso.symm (iso y)) :=
    map_eqvgen iso.symm (fun h => iso.symm.monotone h) path
  apply Quot.eqvGen_sound
  rw [iso.symm_apply_apply,iso.symm_apply_apply] at back
  exact back

variable {G : Type} [GroupLaw G]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

def flatPeripheralLabel (s : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z) : Coset P :=
  (red_flat_covered e P Z p loops_at reach s).choose

omit [Fintype L] [Finite V] in
theorem flat_peripheral_label_spec (s : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    let c := flatPeripheralLabel Z e P p loops_at reach s
    ∃ R : RedCube (Z c.label), s.val.val.face = originalRed Z c.label R ∧
      Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) s.val.val) :=
  (red_flat_covered e P Z p loops_at reach s).choose_spec.1

/-- The red component label is the coset of its peripheral elevation. -/
def redFlatLabels :
    RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z → Coset P :=
  Quot.lift (flatPeripheralLabel Z e P p loops_at reach) (by
    intro x y h
    have entry := flat_peripheral_label_spec Z e P p loops_at reach x
    exact (red_flat_covered e P Z p loops_at reach y).choose_spec.2 _
      (red_flat_elevation_monotone e P Z p sy ir h entry))

theorem red_flat_labels_injective :
    Function.Injective (redFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir e P p loops_at reach) := by
  rintro ⟨x⟩ ⟨y⟩ eq
  change flatPeripheralLabel Z e P p loops_at reach x = flatPeripheralLabel Z e P p loops_at reach y at eq
  have first := flat_peripheral_label_spec Z e P p loops_at reach x
  have second := flat_peripheral_label_spec Z e P p loops_at reach y
  exact Quot.eqvGen_sound (red_flat_related e P Z p sy ir _ x y first (eq.symm ▸ second))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.black_flat_labels_injective
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_flat_labels_injective
