import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionTransfer

/-! Reversing the rim of a face commutes with transfer to a local
resolution piece. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (ports_same_source)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)
variable (faces : Nonempty P.Face) (u : L.Node)

local instance instMulActionFace_wNCyclicHierarchyResolutionReverse : MulAction G P.Face := P.faceAction
noncomputable local instance instMulActionSubtypeMemSubgroupChildStabOrderedFaceElemLocalVertexFstVConnectedComponentGraphLocalComplexChildVertexChildComplex_wNCyclicHierarchyResolutionReverse : MulAction (L.ChildStab faces u) (L.childComplex u).OrderedFace :=
  let _ := L.childAction faces u
  (L.childComplex u).faceAction (L.child_preserves faces u)

theorem reverse_eligible (f : (L.resolutionFaceTransfer faces u).eligible) :
    P.complex.swapLastFace f.val ∈ (L.resolutionFaceTransfer faces u).eligible :=
  (L.faceNode_rotate (P.complex.swapFace f.val)).trans ((L.faceNode_swap f.val).trans f.property)

theorem transfer_reverse (f : (L.resolutionFaceTransfer faces u).eligible) :
    (L.resolutionFaceTransfer faces u).image ⟨P.complex.swapLastFace f.val, L.reverse_eligible faces u f⟩ =
      (L.childComplex u).swapLastFace ((L.resolutionFaceTransfer faces u).image f) := by
  let t := f.val
  let m := L.faceMedian t
  let diff := L.median_distinctTags t
  have rev : L.DistinctTags m (P.complex.swapLastFace t) :=
    ⟨diff.2.2.symm, diff.2.1.symm, diff.1.symm⟩
  obtain ⟨x, y, z⟩ := L.resolutionFaceTransfer_coords faces u f diff
  obtain ⟨x', y', z'⟩ := L.resolutionFaceTransfer_coords faces u
    ⟨P.complex.swapLastFace t, L.reverse_eligible faces u f⟩ rev
  apply Subtype.ext
  refine Prod.ext (L.pack_injective u (x'.trans ?_))
    (Prod.ext (L.pack_injective u (y'.trans ?_)) (L.pack_injective u (z'.trans ?_)))
  · exact (congrArg (Sigma.mk m) (ports_same_source P.complex (L.branch m)
      t.property diff.1 diff.2.2.symm).symm).trans x.symm
  · exact (congrArg (Sigma.mk m) (ports_same_source P.complex (L.branch m)
      (P.complex.rotate (P.complex.rotate t.property)) diff.2.2 diff.2.1.symm).symm).trans z.symm
  · exact (congrArg (Sigma.mk m) (L.faceAt_second_radial t diff).symm).trans y.symm

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement
