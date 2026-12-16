import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageRedInclusion
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageColorLabels

/-! Based red groups project onto exactly the stabilizers of
their developed peripheral cosets, including at terminal stages. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
variable (loops_at : ∀ i, p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g, Path (Z i).Y (p i) g q)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev foot := AugmentedFoot Z (X := X) (o,0)

private def redSliceToFlatStage (i : I) :
    Slice (peripheralSide Z i) (foot (o := o) Z) →
      RedStageLift (D := ∅) (t := 0) (o := o) Z := by
  intro u
  have shape : ∃ A : RedCube (Z i), u.val.face = originalRed Z i A := by
    obtain ⟨A,shape⟩ := u.property
    exact ⟨A,Subtype.ext shape⟩
  refine ⟨⟨u.val,?_⟩,?_⟩
  · obtain ⟨A,shape⟩ := shape
    rw [shape]
    exact ⟨originalRed Z i A,trivial,rfl⟩
  · obtain ⟨A,shape⟩ := shape
    change u.val.face.val.isRight
    rw [shape]
    rfl

def redPartLabel (i : I) :
    Components (pull (foot (o := o) Z) (peripheralSide Z i)) → Coset P :=
  Quot.lift (fun u => stageRedLabel Z e P p loops_at reach (redSliceToFlatStage Z i u)) (by
    intro u v h
    let x := redSliceToFlatStage Z i u
    let y := redSliceToFlatStage Z i v
    have comparable : x ≤ y := h
    have same := congrArg (stageRedLabels Z sy ir e P p loops_at reach) (show
      classOf x.val x.property = classOf y.val y.property from Quot.sound comparable)
    exact same)

theorem red_part_label_read (c : Coset P) (u : RedElevation e P Z p c) :
    redPartLabel Z e P p sy ir loops_at reach c.label
      (inPart (peripheralSide Z c.label) (foot (o := o) Z) (redRoutedSlice Z e P p c u)) = c := by
  let w := redSliceToFlatStage Z c.label (redRoutedSlice Z e P p c u)
  have same : w = fromFlatStageElevation (D := ∅) (t := 0) Z e P p c u := Subtype.ext (Subtype.ext rfl)
  change stageRedLabel Z e P p loops_at reach w = c
  exact (congrArg (stageRedLabel Z e P p loops_at reach) same).trans
    (stage_red_label_of_elevation Z e P p loops_at reach c u)

omit [Fintype L] [Finite V] in
include loops_at in
theorem translated_red_elevation (g : AugmentedDeckGroup (o := o) Z) (c : Coset P)
    (u : RedElevation e P Z p c) :
    letI := Cube.redLabelAction o e P
    ∃ v : RedElevation e P Z p ((projectedDeckEquiv Z) g • c),
      v.val = deck (foot (o := o) Z) g u.val := by
  let _ := Cube.redLabelAction o e P
  let h := (projectedDeckEquiv Z) g
  let k := e.symm (Cube.ambientDeckHom o h)
  let w := deck (foot (o := o) Z) g u.val
  obtain ⟨A,shape,z,point,pos⟩ := u.property
  obtain ⟨l,rel⟩ := left_translate_peripheral_start X o e p loops_at k c
  let path := l.property.append (reaches (Z c.label).Y (p c.label) z)
  let q : sites (Z c.label).Y (p c.label) := ⟨_,_,path⟩
  have read : inclusion X o e k = Cube.word h :=
    congrArg Subtype.val (e.apply_symm_apply (Cube.ambientDeckHom o h))
  refine ⟨⟨w,A,shape,q,(proj_of_path _ _ path).trans point,?_⟩,rfl⟩
  change peripheralStart X o e p (k • c)*(l.val*z.val) = siteCoordinate Z (o,0) (deck (foot (o := o) Z) g u.val)
  rw [←mul_assoc,rel,mul_assoc,pos,site_coordinate_deck,read]

include sy ir loops_at reach in
theorem red_elevation_stabilizer_eq (c : Coset P) (u : RedElevation e P Z p c) :
    letI := Cube.redLabelAction o e P
    ((basedInclusion (peripheralSide Z c.label) (foot (o := o) Z) (redRoutedSlice Z e P p c u)).range).map
        (projectedDeckEquiv Z).toMonoidHom = MulAction.stabilizer (Deck (X := X) (o := o)) c := by
  let _ := Cube.redLabelAction o e P
  refine le_antisymm ?_ (red_elevation_carries_stabilizer Z e P p sy ir loops_at c u)
  rintro h ⟨g,hg,rfl⟩
  obtain ⟨v,read⟩ := translated_red_elevation Z e P p loops_at g c u
  let which := peripheralSide (D := ∅) (t := 0) Z c.label
  let root := foot (o := o) Z
  let s := redRoutedSlice Z e P p c u
  let s' := redRoutedSlice Z e P p (projectedDeckEquiv Z g • c) v
  have moved : inPart which root s' = movePart root which g (inPart which root s) := by
    change inPart which root s' = inPart which root ⟨deck root g u.val,s.property⟩
    exact congrArg (inPart which root) (Subtype.ext read)
  have stays := (fixes_part which root g s).mpr hg
  have tag := congrArg (redPartLabel Z e P p sy ir loops_at reach c.label) (moved.trans stays)
  exact (red_part_label_read Z e P p sy ir loops_at reach (projectedDeckEquiv Z g • c) v).symm.trans
    (tag.trans (red_part_label_read Z e P p sy ir loops_at reach c u))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_elevation_stabilizer_eq
