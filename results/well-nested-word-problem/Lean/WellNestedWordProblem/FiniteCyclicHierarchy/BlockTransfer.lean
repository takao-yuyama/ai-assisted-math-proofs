import WellNestedWordProblem.FiniteCyclicHierarchy.StepTransfer
import WellNestedWordProblem.FiniteCyclicHierarchy.BlockChildren

/-! Each normalization sends an entire minimal family of successive
faces to one block, with every arrow preserved. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

open SimpleGraph WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {G : Type} [Group G] (P : ActionComplex G)

local instance instMulActionV_wNCyclicHierarchyBlockTransfer : MulAction G P.V := P.action
local instance instMulActionFace_wNCyclicHierarchyBlockTransfer : MulAction G P.Face := P.faceAction
local instance instMulActionEdgeBlockVComplex_wNCyclicHierarchyBlockTransfer : MulAction G P.complex.EdgeBlock := P.edgeBlockAction
local instance instMulActionConeBlockVComplex_wNCyclicHierarchyBlockTransfer : MulAction G P.complex.ConeBlock := P.coneBlockAction
local instance instMulActionDartVGraphComplex_wNCyclicHierarchyBlockTransfer : MulAction G P.complex.graph.Dart := P.dartAction

private theorem translate_follow (g : G) {f h : P.Face} (step : P.complex.FollowsFace f h) :
    P.complex.FollowsFace (g • f) (g • h) := by
  exact ⟨congrArg (g • ·) step.1, congrArg (g • ·) step.2.1, fun eq => step.2.2 (by
    change g • f.val.2.1 = g • h.val.2.2 at eq
    simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) eq)⟩

private theorem block_eq_of_minimal {W : Finset P.Face} (h : MinimalLive P.complex.FollowsFace W)
    {f t : P.Face} (hf : f ∈ W) (ht : t ∈ W) :
    P.complex.block (P.inSpoke f) = P.complex.block (P.inSpoke t) := by
  refine h.propagate (fun x => P.complex.block (P.inSpoke f) = P.complex.block (P.inSpoke x))
    ⟨f, hf, rfl⟩ ?_ t ht
  intro a ha hex
  obtain ⟨b, hb, next⟩ := h.live.2 a ha
  have common : P.outSpoke a = P.inSpoke b := by
    apply Dart.ext
    change (a.val.1, a.val.2.2) = (b.val.1, b.val.2.1)
    exact Prod.ext next.1 next.2.1
  have across := P.complex.block_face_across a.property
  exact ⟨b, hb, next, hex.trans (across.trans (congrArg P.complex.block common))⟩

theorem edgeFaceTransfer_advances (B : P.complex.EdgeBlock)
    (card : Nat.card (P.edgeChild B).Orbits = Nat.card P.Orbits) :
    FaceTransfer.AdvancesInCopy (P := P) (Q := P.edgeChild B) (P.edgeFaceTransfer B) := by
  let _ : MulAction (P.EdgeStab B) (P.complex.edgePiece B).OrderedFace := (P.edgeChild B).faceAction
  intro W h
  obtain ⟨f, hf⟩ := h.live.1
  obtain ⟨g, atB⟩ := (P.edgeFaceTransfer B).covers_orbits (P := P) (Q := P.edgeChild B) card f
  have inside (t : P.Face) (ht : t ∈ W) : g • t ∈ (P.edgeFaceTransfer B).eligible := by
    change P.complex.block (g • P.inSpoke t) = B
    change P.complex.block (g • P.inSpoke f) = B at atB
    rw [← P.smul_block, ← P.block_eq_of_minimal h hf ht, P.smul_block]
    exact atB
  have arrow (x : P.Face) (hx : x ∈ W) (y : P.Face) (hy : y ∈ W) (next : P.complex.FollowsFace x y) :
      (P.edgeFaceTransfer B).followsAfter (P := P) (Q := P.edgeChild B) g x y := by
    have next' := P.translate_follow g next
    exact ⟨inside x hx, inside y hy, Subtype.ext next'.1, Subtype.ext next'.2.1,
      fun eq => next'.2.2 (congrArg Subtype.val eq)⟩
  exact ⟨W, fun _ hmem => hmem, g, ⟨h.live.1, fun x hx => by
    obtain ⟨y, hy, step⟩ := h.live.2 x hx
    exact ⟨y, hy, arrow x hx y hy step⟩⟩, fun _ => arrow⟩

theorem coneFaceTransfer_advances (C : P.complex.ConeBlock)
    (card : Nat.card (P.coneChild C).Orbits = Nat.card P.Orbits) :
    FaceTransfer.AdvancesInCopy (P := P) (Q := P.coneChild C) (P.coneFaceTransfer C) := by
  let _ : MulAction (P.ConeStab C) (P.complex.conePiece C).OrderedFace := (P.coneChild C).faceAction
  intro W h
  obtain ⟨f, hf⟩ := h.live.1
  obtain ⟨g, atC⟩ := (P.coneFaceTransfer C).covers_orbits (P := P) (Q := P.coneChild C) card f
  have inside (t : P.Face) (ht : t ∈ W) : g • t ∈ (P.coneFaceTransfer C).eligible := by
    change P.complex.cone (g • t) = C
    change P.complex.cone (g • f) = C at atC
    rw [← P.smul_cone, ← Complex.cone_eq_of_minimal h hf ht, P.smul_cone]
    exact atC
  have arrow (x : P.Face) (hx : x ∈ W) (y : P.Face) (hy : y ∈ W) (next : P.complex.FollowsFace x y) :
      (P.coneFaceTransfer C).followsAfter (P := P) (Q := P.coneChild C) g x y := by
    have next' := P.translate_follow g next
    exact ⟨inside x hx, inside y hy, Subtype.ext next'.1, Subtype.ext next'.2.1,
      fun eq => next'.2.2 (congrArg Subtype.val eq)⟩
  exact ⟨W, fun _ hmem => hmem, g, ⟨h.live.1, fun x hx => by
    obtain ⟨y, hy, step⟩ := h.live.2 x hx
    exact ⟨y, hy, arrow x hx y hy step⟩⟩, fun _ => arrow⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex.coneFaceTransfer_advances
