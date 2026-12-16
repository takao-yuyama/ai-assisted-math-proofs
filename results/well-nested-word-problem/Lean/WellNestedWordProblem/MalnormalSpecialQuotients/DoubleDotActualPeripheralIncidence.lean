import WellNestedWordProblem.MalnormalSpecialQuotients.UniformSeparatedGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotActualEdgeFull
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatCoordinatesUnion

/-! A peripheral subgroup intersecting an actual edge group
infinitely is represented by a red elevation in that edge component. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a, ¬E a a)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev common (a : Hyperplane X) :=
  fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

include geo sy ir in
theorem actual_middle_contains_red_elevation
    (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
    (fresh : a ∉ D) (u : Slice (common (D := D) (t := t) Z a) root) (c : Coset P) :
    letI := Cube.redLabelAction o e P
    Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓
      (cutStabilizer root (side Z a 0) (side Z a 1) (overlapMiddle root (side Z a 0) (side Z a 1) u)).map
        (stageDeckHom Z root start) : Subgroup _) →
      ∃ w : RedElevation e P Z p c,
        Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y)
          (flattenCommonLift Z root start fresh u)
          (redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c w).val := by
  let _ : MulAction (Deck (X := X) (o := o)) (Coset P) := Cube.redLabelAction o e P
  let _ : MulAction (Deck (X := X) (o := o)) (Cube.EdgeCarrierLabel (D := D) (t := t) o a) :=
    Cube.edgeLabelAction o a sy ir
  let mid := flattenCommonLift Z root start fresh u
  let tag := actualFlatLabel (D := D) (t := t) (a := a) Z sy ir e P p geo.frameLoops geo.peripheralConnected
  let S := Cube.transverseGraph (D := D) (t := t) o a e P Z p
  let move := Cube.transverse_graph_moves (D := D) (t := t) o e P Z p geo.frameLoops a sy ir
  intro inf
  have image := actual_middle_stabilizer_projects Z root start fresh sy ir e P p geo.frameLoops geo.peripheralConnected u
  have big : Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓ selectedStabilizer S move (tag mid) :
      Subgroup (Deck (X := X) (o := o))) := image ▸ inf
  have connected : S.Reachable (tag mid) (.inr c) := Cube.all_transverse_components_reach_red
    o e P Z p geo.frameLoops a sy ir geo.delta geo.overlapSmall geo.overlapLarge geo.hyperbolic geo.enough
    geo.wallSeparation (geo.chamberSeparation D t) geo.overlap₄ geo.overlap₈ geo.superconvex geo.cosetsSeparated _ _ big
  obtain ⟨x,inside⟩ := peripheral_support_nonempty X o e P Z p c
  obtain ⟨z,here,_⟩ := peripheral_vertex e P Z p sy ir c x inside
  let w : RedElevation e P Z p c := ⟨z,peripheral_vertex_in_elevation e P Z p here⟩
  let target := redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c w
  have eq : tag target.val = .inr c := by
    have same := ((red_flat_covered e P Z p geo.frameLoops geo.peripheralConnected target).choose_spec.2
      c w.property).symm
    exact (label_of_red_lift Z sy ir e P p geo.frameLoops geo.peripheralConnected target).trans (congrArg Sum.inr same)
  refine ⟨w,?_⟩
  apply (actual_flat_reachable_iff Z sy ir e P p geo.frameLoops geo.peripheralConnected mid target.val).mp
  rw [show (actualFlatLabel Z sy ir e P p geo.frameLoops geo.peripheralConnected target.val) = .inr c from eq]
  exact connected

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_middle_contains_red_elevation
