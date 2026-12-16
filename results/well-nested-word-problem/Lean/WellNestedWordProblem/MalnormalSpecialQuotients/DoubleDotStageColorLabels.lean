import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageColorLifts

/-! The monochromatic components in the whole lifted flat stage
are the cut blocks and the peripheral cosets. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

private theorem map_incidence_paths {A B : Type} [Preorder A] [Preorder B] (f : A → B) (mono : Monotone f)
    {x y : A} (path : Relation.EqvGen (fun u v : A => u ≤ v) x y) :
    Relation.EqvGen (fun u v : B => u ≤ v) (f x) (f y) := by
  induction path with
  | rel _ _ h => exact .rel _ _ (mono h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X}
variable [Fintype L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

abbrev BlackStageComponents :=
  Components (fun x : FlatStageLift (D := D) (t := t) (o := o) Z => ¬flatStageRed Z x)

abbrev RedStageComponents :=
  Components (fun x : FlatStageLift (D := D) (t := t) (o := o) Z => flatStageRed Z x)

private abbrev Live := CutLocal.live X o (D : Set (Hyperplane X)) t

def stageBlackLabel (u : BlackStageLift (D := D) (t := t) (o := o) Z) : Live (D := D) (t := t) (X := X) (o := o) :=
  Cube.physicalComponent o (toFlatStageBlack Z u)

def stageBlackLabels :
    BlackStageComponents (D := D) (t := t) (o := o) Z → Live (D := D) (t := t) (X := X) (o := o) :=
  Quot.lift (stageBlackLabel Z) (by
    intro x y h
    have mon := (flatStageBlackOrderIso Z sy ir).monotone (show x ≤ y from h)
    exact (Cube.physicalComponent_eq o sy ir _ _).mpr (.rel _ _ mon))

theorem stage_black_labels_bijective :
    Function.Bijective (stageBlackLabels (D := D) (t := t) (o := o) Z sy ir) := by
  let φ := flatStageBlackOrderIso (D := D) (t := t) (o := o) Z sy ir
  constructor
  · rintro ⟨u⟩ ⟨v⟩ h
    have eq : Cube.physicalComponent o (φ u) = Cube.physicalComponent o (φ v) := h
    have path := (Cube.physicalComponent_eq o sy ir _ _).mp eq
    have lifted := map_incidence_paths φ.symm φ.symm.monotone path
    rw [φ.symm_apply_apply,φ.symm_apply_apply] at lifted
    exact Quot.eqvGen_sound lifted
  · intro k
    obtain ⟨u,label⟩ := Cube.physicalComponent_surjective (D := D) (t := t) o k
    let v := φ.symm u
    refine ⟨classOf v.val v.property,?_⟩
    change Cube.physicalComponent o (φ (φ.symm u)) = k
    rw [φ.apply_symm_apply,label]

variable {G : Type} [GroupLaw G] (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

omit [Fintype L] [Finite V] in
include loops_at reach in
theorem stage_red_has_label (u : RedStageLift (D := D) (t := t) (o := o) Z) :
    ∃! c : Coset P, ∃ R : RedCube (Z c.label),
      u.val.val.face = originalRed Z c.label R ∧ Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) u.val.val) := by
  obtain ⟨i,R,shape⟩ := flat_stage_red_shape Z u
  exact red_elevation_unique e P Z p loops_at i R u.val.val shape (reach i _)

def stageRedLabel (u : RedStageLift (D := D) (t := t) (o := o) Z) : Coset P :=
  (stage_red_has_label Z e P p loops_at reach u).choose

omit [Fintype L] [Finite V] in
theorem stage_red_label_spec (u : RedStageLift (D := D) (t := t) (o := o) Z) :
    let c := stageRedLabel Z e P p loops_at reach u
    ∃ R : RedCube (Z c.label),
      u.val.val.face = originalRed Z c.label R ∧ Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) u.val.val) :=
  (stage_red_has_label Z e P p loops_at reach u).choose_spec.1

omit [Fintype L] [Finite V] in
theorem stage_red_label_of_elevation (c : Coset P) (u : RedElevation e P Z p c) :
    stageRedLabel Z e P p loops_at reach (fromFlatStageElevation (D := D) (t := t) Z e P p c u) = c :=
  ((stage_red_has_label Z e P p loops_at reach _).choose_spec.2 c u.property).symm

include sy ir in
private theorem stage_red_label_of_le {u v : RedStageLift (D := D) (t := t) (o := o) Z} (h : u ≤ v) :
    stageRedLabel Z e P p loops_at reach u = stageRedLabel Z e P p loops_at reach v := by
  let c := stageRedLabel Z e P p loops_at reach u
  obtain ⟨A,shape_u,tag⟩ := stage_red_label_spec Z e P p loops_at reach u
  obtain ⟨i,B,shape_v⟩ := flat_stage_red_shape Z v
  have face : Cell.Face Z (.inr ⟨c.label,A⟩) (.inr ⟨i,B⟩) := by
    have raw := (show u.val.val ≤ v.val.val from h).choose
    rw [shape_u,shape_v] at raw
    exact raw
  obtain rfl := EndCells.same_red_index Z face
  have tag' := (red_elevation_of_le e P Z p sy ir c u.val.val v.val.val shape_u shape_v h).mp tag
  exact (stage_red_has_label Z e P p loops_at reach v).choose_spec.2 c ⟨B,shape_v,tag'⟩

def stageRedLabels : RedStageComponents (D := D) (t := t) (o := o) Z → Coset P :=
  Quot.lift (stageRedLabel Z e P p loops_at reach)
    (fun _ _ h => stage_red_label_of_le Z sy ir e P p loops_at reach h)

theorem stage_red_labels_bijective :
    Function.Bijective (stageRedLabels (D := D) (t := t) (o := o) Z sy ir e P p loops_at reach) := by
  constructor
  · rintro ⟨u⟩ ⟨v⟩ same
    let c := stageRedLabel Z e P p loops_at reach u
    let x : RedElevation e P Z p c := ⟨u.val.val,stage_red_label_spec Z e P p loops_at reach u⟩
    let sig (b : Coset P) := ∃ R : RedCube (Z b.label), v.val.val.face = originalRed Z b.label R ∧
      Cube.AtPeripheralOrigin e P Z p b R (siteCoordinate Z (o,0) v.val.val)
    let y : RedElevation e P Z p c := ⟨v.val.val,
      (congrArg sig same).mpr (stage_red_label_spec Z e P p loops_at reach v)⟩
    let back := fromFlatStageElevation (D := D) (t := t) Z e P p c
    have path := map_incidence_paths back (fun _ _ h => h) (red_elevation_connected e P Z p sy ir c x y)
    exact Quot.eqvGen_sound path
  · intro c
    obtain ⟨x,hx⟩ := peripheral_support_nonempty X o e P Z p c
    obtain ⟨v,within,_⟩ := peripheral_vertex e P Z p sy ir c x hx
    let p' : RedElevation e P Z p c := ⟨v,peripheral_vertex_in_elevation e P Z p within⟩
    let u := fromFlatStageElevation (D := D) (t := t) Z e P p c p'
    exact ⟨classOf u.val u.property,stage_red_label_of_elevation Z e P p loops_at reach c p'⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.stage_red_labels_bijective
