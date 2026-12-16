import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionMoves
import WellNestedWordProblem.FiniteCyclicHierarchy.ConeBlocks

/-! Each source triangle appears once in the local resolution, at the
median of its three placed orientations. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag port ports_same_source)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)

local instance instMulActionV_wNCyclicHierarchyResolutionFaces : MulAction G P.V := P.action
local instance instMulActionV_wNCyclicHierarchyResolutionFaces_1 : MulAction G S.V := S.vertexAction
local instance instMulActionFace_wNCyclicHierarchyResolutionFaces : MulAction G P.Face := P.faceAction

def DistinctTags (m : S.V) (f : P.Face) : Prop :=
  tag (L.branch m) f.val.1 ≠ tag (L.branch m) f.val.2.1 ∧
  tag (L.branch m) f.val.2.1 ≠ tag (L.branch m) f.val.2.2 ∧
  tag (L.branch m) f.val.2.2 ≠ tag (L.branch m) f.val.1

noncomputable def faceMedian (f : P.Face) : S.V := (L.exists_median f.property).exists.choose

private theorem at_median (f : P.Face) :
    (L.route f.val.1).Median (L.route f.val.2.1) (L.route f.val.2.2) (L.faceMedian f) :=
  (L.exists_median f.property).exists.choose_spec

theorem median_distinctTags (f : P.Face) : L.DistinctTags (L.faceMedian f) f := by
  have around := (L.route f.val.1).median_between _ _ (L.at_median f)
  exact ⟨L.distinct_tags_of_between (P.complex.side f.property).ne around.1,
    L.distinct_tags_of_between (P.complex.side (P.complex.rotate f.property)).ne around.2.1,
    L.distinct_tags_of_between (P.complex.side (P.complex.rotate (P.complex.rotate f.property))).ne around.2.2⟩

theorem faceMedian_eq_of_distinct {m : S.V} (f : P.Face) (distinct : L.DistinctTags m f) :
    L.faceMedian f = m :=
  (L.exists_median f.property).unique (L.at_median f)
    (L.median_of_distinct_tags distinct.1 distinct.2.1 distinct.2.2)

theorem faceMedian_move (g : G) (f : P.Face) : L.faceMedian (g • f) = g • L.faceMedian f := by
  have diff := L.median_distinctTags f
  exact L.faceMedian_eq_of_distinct (g • f)
    ⟨L.tag_move_different g diff.1, L.tag_move_different g diff.2.1, L.tag_move_different g diff.2.2⟩

theorem faceMedian_rotate (f : P.Face) :
    L.faceMedian (P.complex.rotateFace f) = L.faceMedian f :=
  L.faceMedian_eq_of_distinct _ (let h := L.median_distinctTags f; ⟨h.2.1, h.2.2, h.1⟩)

theorem faceMedian_swap (f : P.Face) :
    L.faceMedian (P.complex.swapFace f) = L.faceMedian f :=
  L.faceMedian_eq_of_distinct _ (let h := L.median_distinctTags f; ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩)

noncomputable def faceAt (f : P.Face) {m : S.V} (diff : L.DistinctTags m f) :
    (L.localComplex m).OrderedFace :=
  ⟨(port P.complex (L.branch m) (P.complex.side f.property) diff.1,
    port P.complex (L.branch m) (P.complex.side (P.complex.rotate f.property)) diff.2.1,
    port P.complex (L.branch m) (P.complex.side (P.complex.rotate (P.complex.rotate f.property))) diff.2.2),
    _, _, _, f.property, diff.1, diff.2.1, diff.2.2, rfl, rfl, rfl⟩

theorem faceAt_second_radial (f : P.Face) {m : S.V} (diff : L.DistinctTags m f) :
    (L.faceAt f diff).val.2.1 =
      port P.complex (L.branch m) (P.complex.side f.property).symm diff.1.symm :=
  ports_same_source P.complex (L.branch m) (P.complex.rotate f.property) diff.2.1 diff.1.symm

noncomputable def faceNodeAt (f : P.Face) {m : S.V} (diff : L.DistinctTags m f) : L.Node :=
  L.nodeAt m (L.faceAt f diff).val.1

noncomputable def faceNode (f : P.Face) : L.Node := L.faceNodeAt f (L.median_distinctTags f)

theorem faceNode_eq_at {m : S.V} (f : P.Face) (diff : L.DistinctTags m f) :
    L.faceNode f = L.faceNodeAt f diff := by
  have h := L.faceMedian_eq_of_distinct f diff
  subst m
  rfl

theorem faceNode_move (g : G) (f : P.Face) : L.faceNode (g • f) = L.moveNode g (L.faceNode f) := by
  have diff := L.median_distinctTags f
  have moved : L.DistinctTags (g • L.faceMedian f) (g • f) :=
    ⟨L.tag_move_different g diff.1, L.tag_move_different g diff.2.1, L.tag_move_different g diff.2.2⟩
  rw [L.faceNode_eq_at (g • f) moved, faceNode]
  change L.nodeAt (g • L.faceMedian f) (port _ _ _ moved.1) =
    L.moveNode g (L.nodeAt (L.faceMedian f) (port _ _ _ diff.1))
  rw [L.moveNode_nodeAt, L.moveLocal_port]

theorem faceNodeAt_second (f : P.Face) {m : S.V} (diff : L.DistinctTags m f) :
    L.nodeAt m (L.faceAt f diff).val.2.1 = L.faceNodeAt f diff :=
  congrArg (Sigma.mk m) (ConnectedComponent.sound ((L.localComplex m).side
    (L.faceAt f diff).property).symm.reachable)

theorem faceNodeAt_third (f : P.Face) {m : S.V} (diff : L.DistinctTags m f) :
    L.nodeAt m (L.faceAt f diff).val.2.2 = L.faceNodeAt f diff :=
  congrArg (Sigma.mk m) (ConnectedComponent.sound ((L.localComplex m).side
    ((L.localComplex m).rotate ((L.localComplex m).rotate (L.faceAt f diff).property))).reachable)

theorem faceNode_rotate (f : P.Face) :
    L.faceNode (P.complex.rotateFace f) = L.faceNode f := by
  have h := L.median_distinctTags f
  have h' : L.DistinctTags (L.faceMedian f) (P.complex.rotateFace f) := ⟨h.2.1, h.2.2, h.1⟩
  exact (L.faceNode_eq_at _ h').trans (L.faceNodeAt_second f h)

theorem faceNode_swap (f : P.Face) :
    L.faceNode (P.complex.swapFace f) = L.faceNode f := by
  have h := L.median_distinctTags f
  have h' : L.DistinctTags (L.faceMedian f) (P.complex.swapFace f) := ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩
  rw [L.faceNode_eq_at _ h']
  exact (congrArg (L.nodeAt _) (L.faceAt_second_radial f h).symm).trans (L.faceNodeAt_second f h)

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement
