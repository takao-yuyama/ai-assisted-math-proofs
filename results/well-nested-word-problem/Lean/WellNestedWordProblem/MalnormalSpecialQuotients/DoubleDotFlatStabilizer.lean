import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatLabelAction
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStabilizers

/-! The stabilizer of an actual lifted flat component is the
stabilizer of the corresponding transverse carrier component. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev flat := isFlatCommonFace (D := D) (t := t) (a := a) Z
private abbrev red (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := u.val.face.val.isRight

theorem actual_flat_reachable_iff (u v : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    (Cube.transverseGraph (D := D) (t := t) o a e P Z p).Reachable
      (actualFlatLabel Z sy ir e P p loops_at reach u)
      (actualFlatLabel Z sy ir e P p loops_at reach v) ↔
    Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y) u v := by
  let iso := actualDartGraphIso (D := D) (t := t) (a := a) Z e P p sy ir loops_at reach
  have compare := dart_graph_reachable_iff (red (D := D) (t := t) (a := a) (o := o) Z)
    (lifted_up Z (flat (D := D) (t := t) (a := a) Z) (AugmentedFoot Z (o,0))) u v
  constructor
  · intro seen
    apply compare.mp
    change (Cube.transverseGraph o a e P Z p).Reachable
      (iso (classify (red Z) u)) (iso (classify (red Z) v)) at seen
    have left : iso.symm.toHom (iso (classify (red Z) u)) = classify (red Z) u := iso.toEquiv.symm_apply_apply _
    have right : iso.symm.toHom (iso (classify (red Z) v)) = classify (red Z) v := iso.toEquiv.symm_apply_apply _
    have path := seen.map iso.symm.toHom
    rwa [left,right] at path
  · intro path
    exact (compare.mpr path).map iso.toHom

/-- The geometric component stabilizer in the projected deck action
is exactly the image of the actual based flat inclusion. -/
theorem mem_actual_flat_component_stabilizer (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z)
    (g : AugmentedDeckGroup (o := o) Z) :
    letI := Cube.edgeLabelAction (D := D) (t := t) o a sy ir
    letI := Cube.redLabelAction o e P
    projectedDeckEquiv Z g ∈ selectedStabilizer (Cube.transverseGraph (D := D) (t := t) o a e P Z p)
      (Cube.transverse_graph_moves o e P Z p loops_at a sy ir) (actualFlatLabel Z sy ir e P p loops_at reach u)
    ↔ g ∈ (basedInclusion (flat (D := D) (t := t) (a := a) Z) (AugmentedFoot Z (o,0)) u).range := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Cube.EdgeCarrierLabel (D := D) (t := t) o a) :=
    Cube.edgeLabelAction o a sy ir
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Coset P) := Cube.redLabelAction o e P
  let T := Cube.transverseGraph (D := D) (t := t) o a e P Z p
  let field := flat (D := D) (t := t) (a := a) Z
  let foot := AugmentedFoot Z (X := X) (o,0)
  let v : FlatLift (D := D) (t := t) (a := a) (o := o) Z := ⟨deck foot g u.val,u.property⟩
  let label := actualFlatLabel (D := D) (t := t) (a := a) Z sy ir e P p loops_at reach
  change T.Reachable (label u) (projectedDeckEquiv Z g • label u) ↔
    g ∈ (basedInclusion field foot u).range
  have moved : label v = projectedDeckEquiv Z g • label u :=
    actual_flat_label_moves Z sy ir e P p loops_at reach g u
  rw [←moved]
  change T.Reachable (label u) (label v) ↔ _
  rw [actual_flat_reachable_iff Z sy ir e P p loops_at reach u v]
  constructor
  · intro connected
    exact (fixes_part field foot g u).mp (Quot.eqvGen_sound connected).symm
  · intro hit
    exact Quot.eqvGen_exact ((fixes_part field foot g u).mpr hit).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.mem_actual_flat_component_stabilizer
