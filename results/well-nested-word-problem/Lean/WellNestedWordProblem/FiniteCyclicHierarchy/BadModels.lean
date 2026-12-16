import WellNestedWordProblem.FiniteCyclicHierarchy.StepTransfer

/-! Counterexamples can carry changing finitely generated subgroups.
Keep each subgroup embedded in the original group and induce its
faces to that fixed group. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open WellNestedWordProblem.Classification WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

structure BadModel (G : Type) [Group G] where
  H : Type
  [group : Group H]
  [fg : Group.FG H]
  toRoot : H →* G
  injective : Function.Injective toRoot
  P : ActionComplex H
  bad : ¬ ∃ h, FiniteCyclicHierarchy H h

attribute [instance] BadModel.group BadModel.fg

namespace BadModel

variable {G : Type} [Group G]

noncomputable def count (M : BadModel G) : ℕ := Nat.card M.P.Orbits

abbrev IndFace (M : BadModel G) := M.P.IndFace M.toRoot

def inCopy (M : BadModel G) (a : G) (f : M.P.Face) : M.IndFace :=
  let _ := M.P.faceAction
  Induced.mk M.toRoot a f

abbrev follows (M : BadModel G) : M.IndFace → M.IndFace → Prop :=
  M.P.followsInd M.toRoot

def successor (M : BadModel G) (K : Subgroup M.H) (Q : ActionComplex K)
    (fg : Group.FG K) (bad : ¬ ∃ h, FiniteCyclicHierarchy K h) : BadModel G where
  H := K
  fg := fg
  toRoot := M.toRoot.comp K.subtype
  injective := M.injective.comp K.subtype_injective
  P := Q
  bad := bad

structure Move (A B : BadModel G) where
  back : B.IndFace ≃ A.IndFace
  equivariant : ∀ (g : G) (f : B.IndFace), back (g • f) = g • back f
  copies : ∀ a t, ∃ f, back (B.inCopy a t) = A.inCopy a f
  advances : Advances A.follows (fun x y => B.follows (back.symm x) (back.symm y))

namespace Move

def trans {A B C : BadModel G} (E : Move A B) (F : Move B C) : Move A C where
  back := F.back.trans E.back
  equivariant g f := (congrArg E.back (F.equivariant g f)).trans (E.equivariant g (F.back f))
  copies a t := by
    obtain ⟨b, hb⟩ := F.copies a t
    obtain ⟨f, hf⟩ := E.copies a b
    exact ⟨f, (congrArg E.back hb).trans hf⟩
  advances := E.advances.trans
    (advances_via_equiv E.back.symm (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) F.advances)

theorem symm_equivariant {A B : BadModel G} (E : Move A B) (g : G) (x : A.IndFace) :
    E.back.symm (g • x) = g • E.back.symm x := by
  apply E.back.injective
  rw [E.back.apply_symm_apply, E.equivariant, E.back.apply_symm_apply]

end Move

section Transfer

variable (M : BadModel G) {K : Subgroup M.H} (Q : ActionComplex K)
variable (fg : Group.FG K) (bad : ¬ ∃ h, FiniteCyclicHierarchy K h)

local instance instMulActionHFaceP : MulAction M.H M.P.Face := M.P.faceAction
local instance instMulActionSubtypeHMemSubgroupFace : MulAction K Q.Face := Q.faceAction

variable (F : FaceTransfer M.H K M.P.Face Q.Face)

include F in
theorem count_le : (M.successor K Q fg bad).count ≤ M.count := by
  let _ : Finite (FaceTransfer.Parent (G := M.H) (X := M.P.Face)) := M.P.finiteFaces
  exact F.card_le

variable (card : (M.successor K Q fg bad).count = M.count)

noncomputable def transfer (passing : FaceTransfer.AdvancesInCopy (P := M.P) (Q := Q) F) :
    Move M (M.successor K Q fg bad) where
  back := F.inducedEquiv (P := M.P) (Q := Q) card M.toRoot
  equivariant := F.inducedEquiv_smul (P := M.P) (Q := Q) card M.toRoot
  copies a t := by
    obtain ⟨f, hf⟩ := F.inducedEquiv_in_copy (P := M.P) (Q := Q) card M.toRoot a t
    exact ⟨f.val, hf⟩
  advances := F.advances_induced (P := M.P) (Q := Q) card M.toRoot M.injective passing

theorem transfer_face_in_copy (passing : FaceTransfer.AdvancesInCopy (P := M.P) (Q := Q) F)
    (a : G) (t : Q.Face) :
    ∃ f : F.eligible,
      (M.transfer Q fg bad F card passing).back ((M.successor K Q fg bad).inCopy a t) =
        M.inCopy a f.val :=
  F.inducedEquiv_in_copy (P := M.P) (Q := Q) card M.toRoot a t

end Transfer

theorem inCopy_follows (M : BadModel G) (a : G) (x y : M.P.Face) :
    M.follows (M.inCopy a x) (M.inCopy a y) ↔ M.P.complex.FollowsFace x y :=
  ActionComplex.followsInd_mk M.injective a x y

theorem pair_in_copy (M : BadModel G) {x y : M.IndFace} (next : M.follows x y) :
    ∃ (a : G) (p q : M.P.Face), M.inCopy a p = x ∧ M.inCopy a q = y := by
  let _ := M.P.faceAction
  induction x using Induced.induction with
  | _ a p =>
    obtain ⟨q, hq⟩ := ActionComplex.followsInd_in_copy (P := M.P) (j := M.toRoot) next
    exact ⟨a, p, q, rfl, hq⟩

end BadModel
end WellNestedWordProblem.FiniteCyclicHierarchy
