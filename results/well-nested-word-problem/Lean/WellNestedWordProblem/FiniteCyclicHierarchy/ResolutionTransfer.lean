import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionFaces
import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionChildStabilizers
import WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

/-! The resolution face map to the model carried by a vertex stabilizer. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (port ports_same_source)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)
variable (faces : Nonempty P.Face)

local instance instMulActionV_wNCyclicHierarchyResolutionTransfer : MulAction G P.V := P.action
local instance instMulActionV_wNCyclicHierarchyResolutionTransfer_1 : MulAction G S.V := S.vertexAction
local instance instMulActionFace_wNCyclicHierarchyResolutionTransfer : MulAction G P.Face := P.faceAction

private noncomputable def faceInto (u : L.Node) (f : P.Face) (place : L.faceNode f = u) :
    (L.childComplex u).OrderedFace := by
  let m := L.faceMedian f
  let diff := L.median_distinctTags f
  let q := L.faceAt f diff
  let x := L.unpack u ⟨m, q.val.1⟩ place
  let y := L.unpack u ⟨m, q.val.2.1⟩ ((L.faceNodeAt_second f diff).trans place)
  let z := L.unpack u ⟨m, q.val.2.2⟩ ((L.faceNodeAt_third f diff).trans place)
  exact ⟨(x, y, z), L.local_face_of_pack q.property
    (L.pack_unpack u _ _).symm (L.pack_unpack u _ _).symm (L.pack_unpack u _ _).symm⟩

private theorem faceInto_coords (u : L.Node) (f : P.Face) (place : L.faceNode f = u)
    {m : S.V} (diff : L.DistinctTags m f) :
    let p := L.faceInto u f place
    let q := L.faceAt f diff
    L.pack u p.val.1 = ⟨m, q.val.1⟩ ∧ L.pack u p.val.2.1 = ⟨m, q.val.2.1⟩ ∧
      L.pack u p.val.2.2 = ⟨m, q.val.2.2⟩ := by
  have eq := L.faceMedian_eq_of_distinct f diff
  subst m
  exact ⟨L.pack_unpack u _ _, L.pack_unpack u _ _, L.pack_unpack u _ _⟩

variable (u : L.Node)

noncomputable local instance instMulActionSubtypeMemSubgroupChildStabElemLocalVertexFstVConnectedComponentGraphLocalComplexChildVertex_wNCyclicHierarchyResolutionTransfer : MulAction (L.ChildStab faces u) (L.ChildVertex u) := L.childAction faces u
noncomputable local instance instMulActionSubtypeMemSubgroupChildStabOrderedFaceElemLocalVertexFstVConnectedComponentGraphLocalComplexChildVertexChildComplex_wNCyclicHierarchyResolutionTransfer : MulAction (L.ChildStab faces u) (L.childComplex u).OrderedFace :=
  (L.childComplex u).faceAction (L.child_preserves faces u)

private theorem faceInto_move (g : L.ChildStab faces u) (f : P.Face) (atU : L.faceNode f = u)
    (moved : L.faceNode (g.val • f) = u) :
    L.faceInto u (g.val • f) moved = g • L.faceInto u f atU := by
  let diff := L.median_distinctTags f
  have diff' : L.DistinctTags (g.val • L.faceMedian f) (g.val • f) :=
    ⟨L.tag_move_different g.val diff.1, L.tag_move_different g.val diff.2.1,
      L.tag_move_different g.val diff.2.2⟩
  obtain ⟨x, y, z⟩ := L.faceInto_coords u f atU diff
  obtain ⟨x', y', z'⟩ := L.faceInto_coords u (g.val • f) moved diff'
  apply Subtype.ext
  refine Prod.ext (L.pack_injective u ?_) (Prod.ext (L.pack_injective u ?_) (L.pack_injective u ?_))
  · change L.pack u (L.faceInto u (g.val • f) moved).val.1 =
      L.pack u (g • (L.faceInto u f atU).val.1)
    rw [x', L.pack_smul faces u, x]
    exact (congrArg (Sigma.mk _) (L.moveLocal_port g.val (P.complex.side f.property) diff.1)).symm
  · change L.pack u (L.faceInto u (g.val • f) moved).val.2.1 =
      L.pack u (g • (L.faceInto u f atU).val.2.1)
    rw [y', L.pack_smul faces u, y]
    exact (congrArg (Sigma.mk _) (L.moveLocal_port g.val (P.complex.side (P.complex.rotate f.property)) diff.2.1)).symm
  · change L.pack u (L.faceInto u (g.val • f) moved).val.2.2 =
      L.pack u (g • (L.faceInto u f atU).val.2.2)
    rw [z', L.pack_smul faces u, z]
    exact (congrArg (Sigma.mk _) (L.moveLocal_port g.val
      (P.complex.side (P.complex.rotate (P.complex.rotate f.property))) diff.2.2)).symm

private theorem faceInto_surjective :
    ∀ t : (L.childComplex u).OrderedFace, ∃ (f : P.Face) (atU : L.faceNode f = u), L.faceInto u f atU = t := by
  rintro ⟨⟨a, b, c⟩, tri⟩
  have tri' : (L.localComplex u.fst).face a.val b.val c.val := tri
  obtain ⟨x, y, z, f, xy, yz, zx, ax, by', cz⟩ := tri'
  let t := P.complex.ordered f
  let diff : L.DistinctTags u.fst t := ⟨xy, yz, zx⟩
  have atU : L.faceNode t = u :=
    (L.faceNode_eq_at t diff).trans ((congrArg (L.nodeAt u.fst) ax).trans (L.pack_node u a))
  obtain ⟨ea, eb, ec⟩ := L.faceInto_coords u t atU diff
  refine ⟨t, atU, Subtype.ext (Prod.ext (L.pack_injective u ?_)
    (Prod.ext (L.pack_injective u ?_) (L.pack_injective u ?_)))⟩
  · exact ea.trans (congrArg (Sigma.mk u.fst) ax)
  · exact eb.trans (congrArg (Sigma.mk u.fst) by')
  · exact ec.trans (congrArg (Sigma.mk u.fst) cz)

noncomputable def resolutionFaceTransfer :
    FaceTransfer G (L.ChildStab faces u) P.Face (L.childComplex u).OrderedFace where
  eligible := {f | L.faceNode f = u}
  stays g f atU := (L.faceNode_move g.val f).trans
    ((congrArg (L.moveNode g.val) atU).trans g.property)
  transport g f atU moved := ((congrArg (L.moveNode g) atU).symm.trans
    ((L.faceNode_move g f).symm.trans moved))
  image f := L.faceInto u f.val f.property
  onto t := by
    obtain ⟨f, atU, eq⟩ := L.faceInto_surjective u t
    exact ⟨⟨f, atU⟩, eq⟩
  equivariant g f := L.faceInto_move faces u g f.val f.property _

noncomputable def resolutionChild (ordinary : ¬ S.special u.fst) : ActionComplex (L.ChildStab faces u) where
  V := L.ChildVertex u
  complex := L.childComplex u
  action := L.childAction faces u
  connected := Complex.connectedPiece_connected _ _
  exactness := Complex.connectedPiece_exact _ _ (L.local_exact u.fst)
  preserves := L.child_preserves faces u
  freeEdges := L.child_free_edges faces u ordinary
  cyclicVertices := L.child_cyclic_vertices faces u
  finiteFaces := by
    let _ : Finite (FaceTransfer.Parent (G := G) (X := P.Face)) := P.finiteFaces
    exact (L.resolutionFaceTransfer faces u).finite_child

theorem resolutionFaceTransfer_coords (f : (L.resolutionFaceTransfer faces u).eligible)
    {m : S.V} (diff : L.DistinctTags m f.val) :
    let p := (L.resolutionFaceTransfer faces u).image f
    let q := L.faceAt f.val diff
    L.pack u p.val.1 = ⟨m, q.val.1⟩ ∧ L.pack u p.val.2.1 = ⟨m, q.val.2.1⟩ ∧
      L.pack u p.val.2.2 = ⟨m, q.val.2.2⟩ := L.faceInto_coords u f.val f.property diff

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.resolutionChild
