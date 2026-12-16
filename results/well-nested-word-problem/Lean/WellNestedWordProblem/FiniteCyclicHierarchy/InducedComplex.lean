import WellNestedWordProblem.FiniteCyclicHierarchy.Induced
import WellNestedWordProblem.FiniteCyclicHierarchy.FaceFollowing
import WellNestedWordProblem.FiniteCyclicHierarchy.BlockActions

/-! The successor relation on induced faces can be read in a single
translate whenever it holds along a minimal family. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

open SimpleGraph WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {G H : Type} [Group G] [Group H] (P : ActionComplex H) (j : H →* G)

local instance instMulActionFace_wNCyclicHierarchyInducedComplex : MulAction H P.Face := P.faceAction
local instance instMulActionDartVGraphComplex_wNCyclicHierarchyInducedComplex : MulAction H P.complex.graph.Dart := P.dartAction

abbrev IndFace := Induced.Carrier (X := P.Face) j
abbrev IndDart := Induced.Carrier (X := P.complex.graph.Dart) j

def inSpoke (t : P.Face) : P.complex.graph.Dart :=
  P.complex.dart (P.complex.side t.property)

def outSpoke (t : P.Face) : P.complex.graph.Dart :=
  P.complex.dart (P.complex.side (P.complex.rotate (P.complex.rotate t.property))).symm

def inSpokeInd : P.IndFace j → P.IndDart j :=
  Induced.map j P.inSpoke (fun _ _ => rfl)

def outSpokeInd : P.IndFace j → P.IndDart j :=
  Induced.map j P.outSpoke (fun _ _ => rfl)

def reverseInd : P.IndFace j → P.IndFace j :=
  Induced.map j P.complex.swapLastFace (fun _ _ => rfl)

def sameSpoke (a b : P.IndFace j) : Prop := P.outSpokeInd j a = P.inSpokeInd j b

def followsInd (a b : P.IndFace j) : Prop := P.sameSpoke j a b ∧ P.reverseInd j a ≠ b

private theorem sameSpoke_move (g : G) (a b : P.IndFace j) :
    P.sameSpoke j (g • a) (g • b) ↔ P.sameSpoke j a b := by
  induction a using Induced.induction with
  | _ x a =>
    induction b using Induced.induction with
    | _ y b =>
      change Induced.mk j (g * x) (P.outSpoke a) = Induced.mk j (g * y) (P.inSpoke b) ↔
        Induced.mk j x (P.outSpoke a) = Induced.mk j y (P.inSpoke b)
      simp only [Induced.mk_eq, mul_assoc, mul_right_inj]

theorem followsInd_move (g : G) (a b : P.IndFace j) :
    P.followsInd j (g • a) (g • b) ↔ P.followsInd j a b := by
  have rot : P.reverseInd j (g • a) = g • P.reverseInd j a := by
    induction a using Induced.induction with
    | _ x a => rfl
  unfold followsInd
  rw [rot]
  refine and_congr (P.sameSpoke_move j g a b) (not_congr ⟨fun eq => ?_, congrArg (g • ·)⟩)
  simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) eq

theorem inducedDart_free (d : P.IndDart j) (g : G) (fixed : g • d = d) : g = 1 := by
  induction d using Induced.induction with
  | _ a d =>
    change Induced.mk j (g * a) d = Induced.mk j a d at fixed
    obtain ⟨h, atA, atD⟩ := (Induced.mk_eq j).mp fixed
    have one : h = 1 := P.freeEdges h d.adj (congrArg (fun d : P.complex.graph.Dart => d.fst) atD.symm)
      (congrArg (fun d : P.complex.graph.Dart => d.snd) atD.symm)
    rw [one, j.map_one, mul_one] at atA
    exact mul_right_cancel (atA.trans (one_mul a).symm)

theorem followsInd_free (x y : P.IndFace j) (g h : G)
    (first : P.followsInd j x (g • y)) (second : P.followsInd j x (h • y)) : g = h := by
  have equiv (a : G) : P.inSpokeInd j (a • y) = a • P.inSpokeInd j y := by
    induction y using Induced.induction with
    | _ y t => rfl
  have same := first.1.symm.trans second.1
  rw [equiv g, equiv h] at same
  have fixed : (h⁻¹ * g) • P.inSpokeInd j y = P.inSpokeInd j y := by
    rw [mul_smul, same, inv_smul_smul]
  exact inv_mul_eq_one.mp (P.inducedDart_free j _ _ fixed) |>.symm

variable {P j}

theorem followsInd_mk (injective : Function.Injective j) (a : G) (x y : P.Face) :
    P.followsInd j (Induced.mk j a x) (Induced.mk j a y) ↔ P.complex.FollowsFace x y := by
  change (Induced.mk j a (P.outSpoke x) = Induced.mk j a (P.inSpoke y) ∧
      Induced.mk j a (P.complex.swapLastFace x) ≠ Induced.mk j a y) ↔ _
  have deq : P.outSpoke x = P.inSpoke y ↔ x.val.1 = y.val.1 ∧ x.val.2.2 = y.val.2.1 :=
    ⟨fun h => ⟨congrArg (fun d : P.complex.graph.Dart => d.fst) h, congrArg (fun d : P.complex.graph.Dart => d.snd) h⟩, fun ⟨h, t⟩ => by
      apply Dart.ext
      change (x.val.1, x.val.2.2) = (y.val.1, y.val.2.1)
      exact Prod.ext h t⟩
  refine ⟨fun ⟨edge, no⟩ => ?_, fun ⟨center, next, no⟩ => ?_⟩
  · obtain ⟨center, next⟩ := deq.mp (Induced.fixedCopy_inj j injective a edge)
    exact ⟨center, next, fun eq => no
      (congrArg (Induced.mk j a) (Subtype.ext (Prod.ext center (Prod.ext next eq))))⟩
  · refine ⟨congrArg (Induced.mk j a) (deq.mpr ⟨center, next⟩), fun eq => no ?_⟩
    exact congrArg (fun p : P.Face => p.val.2.2) (Induced.fixedCopy_inj j injective a eq)

theorem followsInd_in_copy {a : G} {x : P.Face} {t : P.IndFace j}
    (step : P.followsInd j (Induced.mk j a x) t) :
    ∃ y : P.Face, Induced.mk j a y = t := by
  induction t using Induced.induction with
  | _ b t =>
    have edge : Induced.mk j a (P.outSpoke x) = Induced.mk j b (P.inSpoke t) := step.1
    obtain ⟨k, same, _⟩ := (Induced.mk_eq j).mp edge
    exact ⟨k • t, (Induced.shift j a k t).trans (congrArg (fun c => Induced.mk j c t) same)⟩

theorem minimal_in_copy {W : Finset (P.IndFace j)} (live : MinimalLive (P.followsInd j) W) :
    ∃ a : G, ∀ t ∈ W, ∃ y : P.Face, Induced.mk j a y = t := by
  obtain ⟨f, hf⟩ := live.live.1
  induction f using Induced.induction with
  | _ a f =>
    refine ⟨a, live.propagate _ ⟨_, hf, f, rfl⟩ ?_⟩
    intro y hy into
    obtain ⟨u, hu, step⟩ := live.live.2 y hy
    obtain ⟨v, eq⟩ := into
    exact ⟨u, hu, step, followsInd_in_copy (eq.symm ▸ step)⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex.minimal_in_copy
