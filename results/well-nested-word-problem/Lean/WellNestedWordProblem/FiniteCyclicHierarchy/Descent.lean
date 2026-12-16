import WellNestedWordProblem.FiniteCyclicHierarchy.BadModels
import WellNestedWordProblem.FiniteCyclicHierarchy.Normalization
import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionAdvance
import WellNestedWordProblem.FiniteCyclicHierarchy.MedianObstruction

/-! A least counterexample admits normalized successors of the same
face-orbit count. A successor cannot retain every adjacent pair. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.BadModel

open WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs WellNestedWordProblem.Classification
variable {G : Type} [Group G]

structure Normalization (A : BadModel G) where
  target : BadModel G
  sameCount : target.count = A.count
  normalized : Normalized target.P
  move : Move A target

theorem normalize (tf : ∀ g : G, IsOfFinOrder g → g = 1) (A : BadModel G)
    (least : ∀ B : BadModel G, A.count ≤ B.count) : Nonempty (Normalization A) := by
  have freeA := torsionfree_preimage tf A.toRoot A.injective
  obtain ⟨B, fg, bad⟩ := A.P.bad_edge_block freeA A.bad
  let E := A.successor (A.P.EdgeStab B) (A.P.edgeChild B) fg bad
  have ec : E.count = A.count := le_antisymm
    (A.count_le (A.P.edgeChild B) fg bad (A.P.edgeFaceTransfer B)) (least E)
  let moveE : Move A E := A.transfer (A.P.edgeChild B) fg bad (A.P.edgeFaceTransfer B) ec
    (A.P.edgeFaceTransfer_advances B ec)
  have freeE := torsionfree_preimage tf E.toRoot E.injective
  have single : ∀ a b : E.P.complex.graph.Dart, E.P.complex.block a = E.P.complex.block b :=
    A.P.complex.edgePiece_single_block B
  obtain ⟨C, cFg, cBad⟩ := E.P.bad_cone_block freeE E.bad single
  let N := E.successor (E.P.ConeStab C) (E.P.coneChild C) cFg cBad
  have nc : N.count = E.count := le_antisymm
    (E.count_le (E.P.coneChild C) cFg cBad (E.P.coneFaceTransfer C)) (ec.symm ▸ least N)
  let moveN : Move E N := E.transfer (E.P.coneChild C) cFg cBad (E.P.coneFaceTransfer C) nc
    (E.P.coneFaceTransfer_advances C nc)
  exact ⟨⟨N, nc.trans ec, Normalized.of_conePiece E.P C, moveE.trans moveN⟩⟩

structure Descent (A : BadModel G) extends Normalization A where
  loses : ¬ ∀ W : Finset A.P.Face, MinimalLive A.P.complex.FollowsFace W →
    ∀ p ∈ W, ∀ q ∈ W, A.P.complex.FollowsFace p q →
      target.follows (move.back.symm (A.inCopy 1 p)) (move.back.symm (A.inCopy 1 q))

theorem descend (tf : ∀ g : G, IsOfFinOrder g → g = 1) (directions : CyclicDirections G)
    (A : BadModel G) (nA : Normalized A.P)
    (least : ∀ B : BadModel G, A.count ≤ B.count) : Nonempty (Descent A) := by
  let _ := A.P.faceAction
  have freeA := torsionfree_preimage tf A.toRoot A.injective
  have faces := A.P.face_inhabited_of_no_hierarchy freeA A.bad
  let dirs := directions.restrict A.toRoot A.injective
  obtain ⟨S⟩ := resolutionTree_of_no_hierarchy dirs freeA A.bad
  obtain ⟨L⟩ := placement_exists A.P S dirs freeA
  obtain ⟨u, ordinary, fg, bad⟩ := L.resolved_bad_stabilizer faces freeA nA.edges A.bad
  let Q := L.resolutionChild faces u ordinary
  let R := A.successor (L.ChildStab faces u) Q fg bad
  let _ : MulAction (L.ChildStab faces u) (L.childComplex u).OrderedFace := Q.faceAction
  let F := L.resolutionFaceTransfer faces u
  have rc : R.count = A.count := le_antisymm (A.count_le Q fg bad F) (least R)
  have passing : FaceTransfer.AdvancesInCopy (P := A.P) (Q := Q) F :=
    L.resolutionFaceTransfer_advances faces u ordinary rc
  let moveR : Move A R := A.transfer Q fg bad F rc passing
  obtain ⟨N⟩ := normalize tf R (fun X => rc.symm ▸ least X)
  let total := moveR.trans N.move
  refine ⟨⟨⟨N.target, N.sameCount.trans rc, N.normalized, total⟩, fun all => ?_⟩⟩
  apply L.median_obstruction faces nA.cones
  intro W minimal p hp q hq arrow
  obtain ⟨a, t, v, ht, hv⟩ := N.target.pair_in_copy (all W minimal p hp q hq arrow)
  have lift (x : A.P.Face) (s : N.target.P.Face)
      (eq : N.target.inCopy a s = total.back.symm (A.inCopy 1 x)) :
      ∃ f : F.eligible, A.inCopy 1 x = A.inCopy a f.val := by
    obtain ⟨s', hs'⟩ := N.move.copies a s
    obtain ⟨f, hf⟩ := A.transfer_face_in_copy Q fg bad F rc passing a s'
    refine ⟨f, ?_⟩
    calc
      A.inCopy 1 x = total.back (N.target.inCopy a s) := by rw [eq, Equiv.apply_symm_apply]
      _ = moveR.back (R.inCopy a s') := congrArg moveR.back hs'
      _ = _ := hf
  obtain ⟨fp, fEq⟩ := lift p t ht
  obtain ⟨fq, gEq⟩ := lift q v hv
  obtain ⟨g, gRoot, gMove⟩ := (Induced.mk_eq A.toRoot).mp fEq
  obtain ⟨h, hRoot, hMove⟩ := (Induced.mk_eq A.toRoot).mp gEq
  have eq : g = h := A.injective (mul_left_cancel (gRoot.trans hRoot.symm))
  have pMedian : L.faceMedian fp.val = u.fst := congrArg Sigma.fst fp.property
  have qMedian : L.faceMedian fq.val = u.fst := congrArg Sigma.fst fq.property
  rw [gMove, hMove, L.faceMedian_move, L.faceMedian_move, pMedian, qMedian, eq]

end WellNestedWordProblem.FiniteCyclicHierarchy.BadModel
