import WellNestedWordProblem.MalnormalSpecialQuotients.ActualCommonRedSlice
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageRedInclusion
import WellNestedWordProblem.MalnormalSpecialQuotients.FullyElliptic

/-! An infinite peripheral intersection with a side is seen in an
incident common component. The side therefore contains the indicated
red elevation in the original ambient coordinates. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section

variable {C : Type} [Preorder C] (root : FreeGroupoid C) (P Q : C → Prop)

theorem common_rep_of_side_edge {u v : CutNode root P Q}
    (edge : (Cut root P Q).Adj u v)
    (side : ∀ k : Overlap (pull root P) (pull root Q), u ≠ .middle k) :
    ∃ w : Slice (fun x => P x ∧ Q x) root,
      v = overlapMiddle root P Q w ∧
      (cutStabilizer root P Q u ⊓ cutStabilizer root P Q v : Subgroup (End root)) =
        cutStabilizer root P Q (overlapMiddle root P Q w) := by
  cases edge with
  | left k =>
    induction k using Quot.ind with
    | _ w => exact ⟨w,rfl,left_edge_stabilizer root P Q _⟩
  | right k =>
    induction k using Quot.ind with
    | _ w => exact ⟨w,rfl,right_edge_stabilizer root P Q _⟩
  | fromLeft k => exact (side k rfl).elim
  | fromRight k => exact (side k rfl).elim

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev lower := side (D := D) (t := t) Z a 0
private abbrev upper := side (D := D) (t := t) Z a 1
private abbrev common := fun x : Stage Z D t => lower (a := a) Z x ∧ upper (a := a) Z x

theorem side_with_infinite_intersection_contains_red
    (geo : ArtinWall.SeparatedGeometry X o e P Z p)
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (fresh : a ∉ D) (faithful : Function.Injective (stageDeckHom Z root start))
    (c : Coset P) (parent : Slice (peripheralSide Z c.label) root)
    (seen : ∃ R : RedCube (Z c.label),
      (redStageAmbientLift Z c.label root start parent).val.face = originalRed Z c.label R ∧
      Cube.AtPeripheralOrigin e P Z p c R
        (siteCoordinate Z (o,0) (redStageAmbientLift Z c.label root start parent).val))
    (v : CutNode root (lower (a := a) Z) (upper (a := a) Z))
    (side : ∀ k : Overlap (pull root (lower (a := a) Z)) (pull root (upper (a := a) Z)), v ≠ .middle k) :
    letI := Cube.redLabelAction o e P
    Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓
      (cutStabilizer root (lower (a := a) Z) (upper (a := a) Z) v).map (stageDeckHom Z root start) : Subgroup _) →
      ∃ w : Slice (common (a := a) Z) root,
        (Cut root (lower (a := a) Z) (upper (a := a) Z)).Adj v
          (overlapMiddle root (lower (a := a) Z) (upper (a := a) Z) w) ∧
        peripheralSide Z c.label w.val.face ∧
        ∃ red : RedElevation e P Z p c, ambientSiteFromStage Z root start w.val = red.val := by
  let U := lower (D := D) (t := t) (a := a) Z
  let V := upper (D := D) (t := t) (a := a) Z
  let _ : MulAction (End root) (CutNode root U V) := deckAction root U V
  let _ : MulAction (Deck (X := X) (o := o)) (Coset P) := Cube.redLabelAction o e P
  let φ := stageDeckHom Z root start
  let A := MulAction.stabilizer (Deck (X := X) (o := o)) c
  intro large
  obtain ⟨w₀,fixes⟩ := reached_peripheral_fixes_middle Z root start e P p sy ir geo.frameLoops
    faithful a c parent seen
  let u₀ := overlapMiddle root U V w₀
  have at_u : A.comap φ ≤ MulAction.stabilizer (End root) u₀ :=
    fun g h => fixes g h
  obtain ⟨v',edge,towards⟩ := TreeFilling.common_stabilizer_at_incident_edge
    (cutting_tree Z root a) (preserves root U V) (A.comap φ) u₀ v at_u
    (side (inPart (fun x => U x ∧ V x) root w₀))
  obtain ⟨u,same,intersection⟩ := common_rep_of_side_edge root U V edge side
  have contained :
      (A ⊓ (cutStabilizer root U V v).map φ : Subgroup _) ≤
        A ⊓ ((cutStabilizer root U V v ⊓ cutStabilizer root U V v').map φ) := by
    rintro h ⟨peripheral,⟨g,fix_v,read⟩⟩
    have belongs : φ g ∈ A := read.symm ▸ peripheral
    exact ⟨peripheral,⟨g,⟨fix_v,towards ⟨belongs,fix_v⟩⟩,read⟩⟩
  have edge_big := Infinite.of_injective (Subgroup.inclusion contained) (Subgroup.inclusion_injective contained)
  have mid_big : Infinite (A ⊓ (cutStabilizer root U V (overlapMiddle root U V u)).map φ : Subgroup _) :=
    (congrArg (fun B : Subgroup (End root) => Infinite (A ⊓ B.map φ : Subgroup _)) intersection).mp edge_big
  obtain ⟨w,connected,red,model,read⟩ :=
    actual_middle_red_slice Z root start fresh e P p geo sy ir u c mid_big
  refine ⟨w,?_,red,model,read⟩
  have eq : overlapMiddle root U V w = v' := (congrArg CutGraph.Point.middle connected).trans same.symm
  exact eq.symm ▸ edge

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.side_with_infinite_intersection_contains_red
