import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalCutTree

/-! On a subdivided cut tree the stabilizer of an incidence
edge is exactly the stabilizer of its middle vertex. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section

variable {C : Type} [Preorder C] (o : FreeGroupoid C) (P Q : C → Prop)

local instance instMulActionEndFreeGroupoidCutNode_wNMSQTDoubleDotEdgeGroups : MulAction (End o) (CutNode o P Q) := deckAction o P Q

def cutStabilizer (v : CutNode o P Q) : Subgroup (End o) := MulAction.stabilizer (End o) v

abbrev overlapMiddle (a : Slice (fun x => P x ∧ Q x) o) : CutNode o P Q :=
  .middle (inPart _ o a)

theorem middle_stabilizer_range (a : Slice (fun x => P x ∧ Q x) o) :
    MulAction.stabilizer (End o) (overlapMiddle o P Q a) =
      (basedInclusion (fun x => P x ∧ Q x) o a).range := by
  ext g
  change Point.middle (movePart o (fun x => P x ∧ Q x) g (inPart _ o a)) =
      Point.middle (inPart _ o a) ↔ _
  exact ⟨fun h => (fixes_part _ o g a).mp (Point.middle.inj h),
    fun h => congrArg Point.middle ((fixes_part _ o g a).mpr h)⟩

/-- Whenever the common space has faithful inclusion, its based
group is isomorphic to its actual middle stabilizer in the tree. -/
def commonGroupEquivStabilizer (a : Slice (fun x => P x ∧ Q x) o)
    (faithful : Function.Injective ((fromPart (fun x => P x ∧ Q x)).mapEnd (FreeGroupoid.mk (projected _ o a)))) :
    End (FreeGroupoid.mk (projected _ o a)) ≃*
      MulAction.stabilizer (End o) (overlapMiddle o P Q a) := by
  let F := basedInclusion (fun x => P x ∧ Q x) o a
  have frame : Function.Injective (Frames.changeBase a.val.route) := by
    intro h k eq
    apply (cancel_epi a.val.route).mp
    apply (cancel_mono (Groupoid.inv a.val.route)).mp
    simpa only [Frames.changeBase,MonoidHom.coe_mk,OneHom.coe_mk,Category.assoc] using eq
  have injective : Function.Injective F := frame.comp faithful
  exact (MonoidHom.ofInjective (f := F) injective).trans
    (MulEquiv.subgroupCongr (middle_stabilizer_range o P Q a).symm)

private theorem fixes_left_of_middle (g : End o) (u : Overlap (pull o P) (pull o Q))
    (fix : move o P Q g (.middle u) = .middle u) :
    move o P Q g (.left (leftSide (pull o P) (pull o Q) u)) =
      .left (leftSide (pull o P) (pull o Q) u) := by
  have h := Point.middle.inj fix
  apply congrArg Point.left
  have commute : movePart o P g (leftSide (pull o P) (pull o Q) u) =
      leftSide (pull o P) (pull o Q) (movePart o (fun x => P x ∧ Q x) g u) := by
    induction u using Quot.ind with
    | _ x => rfl
  exact commute.trans (congrArg (leftSide (pull o P) (pull o Q)) h)

private theorem fixes_right_of_middle (g : End o) (u : Overlap (pull o P) (pull o Q))
    (fix : move o P Q g (.middle u) = .middle u) :
    move o P Q g (.right (rightSide (pull o P) (pull o Q) u)) =
      .right (rightSide (pull o P) (pull o Q) u) := by
  have h := Point.middle.inj fix
  apply congrArg Point.right
  have commute : movePart o Q g (rightSide (pull o P) (pull o Q) u) =
      rightSide (pull o P) (pull o Q) (movePart o (fun x => P x ∧ Q x) g u) := by
    induction u using Quot.ind with
    | _ x => rfl
  exact commute.trans (congrArg (rightSide (pull o P) (pull o Q)) h)

theorem left_edge_stabilizer (u : Overlap (pull o P) (pull o Q)) :
    (cutStabilizer o P Q (.left (leftSide (pull o P) (pull o Q) u)) ⊓
      cutStabilizer o P Q (.middle u) : Subgroup (End o)) =
      cutStabilizer o P Q (.middle u) := by
  apply inf_eq_right.mpr
  exact fun g h => fixes_left_of_middle o P Q g u h

theorem right_edge_stabilizer (u : Overlap (pull o P) (pull o Q)) :
    (cutStabilizer o P Q (.right (rightSide (pull o P) (pull o Q) u)) ⊓
      cutStabilizer o P Q (.middle u) : Subgroup (End o)) =
      cutStabilizer o P Q (.middle u) := by
  apply inf_eq_right.mpr
  exact fun g h => fixes_right_of_middle o P Q g u h

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover.commonGroupEquivStabilizer
