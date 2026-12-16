import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotDartGraphIso
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTransverseAction

/-! The deck action on actual lifted flat cells induces the
earlier actions on the physical black and peripheral labels. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}

abbrev AugmentedDeckGroup := End (AugmentedFoot Z (X := X) (o,0))

def projectedDeckEquiv :
    AugmentedDeckGroup (o := o) Z ≃* End (Cube.Foot (X := X) (o,0)) :=
  (uncut (t := 0) Z).fullyFaithfulFunctor.mulEquivEnd (AugmentedFoot Z (o,0))

theorem black_projection_deck (g : AugmentedDeckGroup (o := o) Z) (u : AugmentedSite Z (o,0)) :
    blackProjection Z (o,0) (deck _ g u) =
      deck _ (projectedDeckEquiv Z g) (blackProjection Z (o,0) u) := by
  let F := (uncut (t := 0) Z).functor
  let h : End (Cube.Foot (X := X) (o,0)) := projectedDeckEquiv Z g
  have reads : F.map (CategoryTheory.inv g) = CategoryTheory.inv h := F.map_inv g
  exact congrArg (Site.mk (project Z u.face))
    ((F.map_comp (CategoryTheory.inv g) u.route).trans
      (congrArg (fun v => v ≫ F.map u.route) reads))

theorem site_coordinate_deck (g : AugmentedDeckGroup (o := o) Z) (u : AugmentedSite Z (o,0)) :
    siteCoordinate Z (o,0) (deck _ g u) = Cube.word (projectedDeckEquiv Z g) * siteCoordinate Z (o,0) u := by
  unfold siteCoordinate
  rw [black_projection_deck,Cube.deck_coordinate]

variable [Fintype L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

private theorem wall_label_deck (g : End (Cube.Foot (X := X) (o,0)))
    (u : Cube.WallSite (D := D) (t := t) o a) :
    letI := Cube.edgeLabelAction (D := D) (t := t) o a sy ir
    Cube.edgeLabel o a (Cube.wallDeck g u) = g • Cube.edgeLabel o a u := by
  let b := Cube.edgeLabel o a u
  let w := b.property.choose
  have same : Cube.WallConnected u w := (Cube.wall_component_iff_labels sy ir u w).mpr
    ⟨congrArg Prod.fst b.property.choose_spec.symm,congrArg Prod.snd b.property.choose_spec.symm⟩
  change Cube.edgeLabel o a (Cube.wallDeck g u) = Cube.edgeLabel o a (Cube.wallDeck g w)
  obtain ⟨cut_,coset⟩ := (Cube.wall_component_iff_labels sy ir _ _).mp (Cube.wall_deck_connected g same)
  exact Subtype.ext (Prod.ext cut_ coset)

omit [Fintype L] [Finite V] in
theorem to_wall_deck (g : AugmentedDeckGroup (o := o) Z)
    (u : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    toWall Z ⟨⟨deck _ g u.val.val,u.val.property⟩,u.property⟩ =
      Cube.wallDeck (projectedDeckEquiv Z g) (toWall Z u) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [←to_wall_projection]
  change blackProjection Z (o,0) (deck _ g u.val.val) =
    deck _ (projectedDeckEquiv Z g) (toWall Z u).val.val
  rw [black_projection_deck,to_wall_projection]

variable {G : Type} [GroupLaw G]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))

omit [Fintype L] [Finite V] in
include loops_at in
private theorem red_origin_translated (g : G) (c : Coset P) (A : RedCube (Z c.label)) {x : Artin E}
    (old : Cube.AtPeripheralOrigin e P Z p c A x) :
    Cube.AtPeripheralOrigin e P Z p (g • c) A (inclusion X o e g * x) := by
  obtain ⟨k,moved⟩ := left_translate_peripheral_start X o e p loops_at g c
  obtain ⟨v,point,read⟩ := old
  let path := k.property.append (reaches (Z c.label).Y (p c.label) v)
  let w : sites (Z c.label).Y (p c.label) := ⟨_,_,path⟩
  refine ⟨w,(proj_of_path (Z c.label).Y w path).trans point,?_⟩
  change peripheralStart X o e p (g • c) * (k.val*v.val) = inclusion X o e g * x
  rw [←mul_assoc,moved,mul_assoc,read]

variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

omit [Fintype L] [Finite V] in
theorem red_flat_label_deck (g : AugmentedDeckGroup (o := o) Z)
    (u : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    letI := Cube.redLabelAction o e P
    flatPeripheralLabel Z e P p loops_at reach ⟨⟨deck _ g u.val.val,u.val.property⟩,u.property⟩ =
      projectedDeckEquiv Z g • flatPeripheralLabel Z e P p loops_at reach u := by
  let h := projectedDeckEquiv Z g
  let k := e.symm (Cube.ambientDeckHom o h)
  let c := flatPeripheralLabel Z e P p loops_at reach u
  let v : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z := ⟨⟨deck _ g u.val.val,u.val.property⟩,u.property⟩
  obtain ⟨R,shape,tag⟩ := flat_peripheral_label_spec Z e P p loops_at reach u
  have read : inclusion X o e k = Cube.word h :=
    congrArg Subtype.val (e.apply_symm_apply (Cube.ambientDeckHom o h))
  have v_tag : Cube.AtPeripheralOrigin e P Z p (k • c) R (siteCoordinate Z (o,0) v.val.val) := by
    change Cube.AtPeripheralOrigin e P Z p (k • c) R (siteCoordinate Z (o,0) (deck _ g u.val.val))
    rw [site_coordinate_deck,←read]
    exact red_origin_translated Z e P p loops_at k c R tag
  exact ((red_flat_covered e P Z p loops_at reach v).choose_spec.2 (k • c) ⟨R,shape,v_tag⟩).symm

private abbrev isRed (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := u.val.face.val.isRight

def actualFlatLabel (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    Cube.EdgeCarrierLabel (D := D) (t := t) o a ⊕ Coset P :=
  (actualDartGraphIso Z e P p sy ir loops_at reach) (classify (isRed Z) u)

theorem actual_flat_label_moves (g : AugmentedDeckGroup (o := o) Z)
    (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    letI := Cube.edgeLabelAction (D := D) (t := t) o a sy ir
    letI := Cube.redLabelAction o e P
    actualFlatLabel Z sy ir e P p loops_at reach ⟨deck _ g u.val,u.property⟩ =
      projectedDeckEquiv Z g • actualFlatLabel Z sy ir e P p loops_at reach u := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Cube.EdgeCarrierLabel (D := D) (t := t) o a) :=
    Cube.edgeLabelAction o a sy ir
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Coset P) := Cube.redLabelAction o e P
  let v : FlatLift (D := D) (t := t) (a := a) (o := o) Z := ⟨deck _ g u.val,u.property⟩
  change actualFlatLabel Z sy ir e P p loops_at reach v =
    projectedDeckEquiv Z g • actualFlatLabel Z sy ir e P p loops_at reach u
  unfold actualFlatLabel
  by_cases red : isRed Z u
  · have red_v : isRed Z v := red
    rw [red_kind (isRed Z) red,red_kind (isRed Z) red_v]
    exact congrArg Sum.inr (red_flat_label_deck Z e P p loops_at reach g ⟨u,red⟩)
  · have black_v : ¬ isRed Z v := red
    rw [black_kind (isRed Z) red,black_kind (isRed Z) black_v]
    apply congrArg Sum.inl
    change Cube.edgeLabel o a (toWall Z ⟨v,black_v⟩) =
      projectedDeckEquiv Z g • Cube.edgeLabel o a (toWall Z ⟨u,red⟩)
    exact (congrArg (Cube.edgeLabel o a) (to_wall_deck Z g ⟨u,red⟩)).trans
      (wall_label_deck sy ir (projectedDeckEquiv Z g) (toWall Z ⟨u,red⟩))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_flat_label_moves
