import WellNestedWordProblem.FiniteCyclicHierarchy.BlockActions
import WellNestedWordProblem.FiniteCyclicHierarchy.PieceConnectivity
import WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

/-! Vertex stabilizers of the block trees act on the associated pieces.
The face transfer records the complete set of faces carried to each
piece, with its orbit bound. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

variable {G : Type} [Group G] (P : ActionComplex G)

local instance instMulActionV_wNCyclicHierarchyBlockChildren : MulAction G P.V := P.action
local instance instMulActionFace_wNCyclicHierarchyBlockChildren : MulAction G P.Face := P.faceAction
local instance instMulActionEdgeBlockVComplex_wNCyclicHierarchyBlockChildren : MulAction G P.complex.EdgeBlock := P.edgeBlockAction
local instance instMulActionConeBlockVComplex_wNCyclicHierarchyBlockChildren : MulAction G P.complex.ConeBlock := P.coneBlockAction
local instance instMulActionSideEdgeVComplex_wNCyclicHierarchyBlockChildren : MulAction G P.complex.SideEdge := P.sideAction
local instance instMulActionDartVGraphComplex_wNCyclicHierarchyBlockChildren : MulAction G P.complex.graph.Dart := P.dartAction

@[instance_reducible] private def partAction {H : Subgroup G} {W : Set P.V}
    (pres : ∀ (g : H) {v}, v ∈ W → (g : G) • v ∈ W) : MulAction H W where
  smul g v := ⟨(g : G) • v.val, pres g v.property⟩
  one_smul v := Subtype.ext (one_smul G v.val)
  mul_smul g h v := Subtype.ext (mul_smul (g : G) (h : G) v.val)

theorem part_cyclic {H : Subgroup G} {W : Set P.V}
    (pres : ∀ (g : H) {v}, v ∈ W → (g : G) • v ∈ W) (x : W) :
    let _ := P.partAction pres
    IsCyclic (MulAction.stabilizer H x) := by
  let _ := P.partAction pres
  let _ := P.cyclicVertices x.val
  let hom : MulAction.stabilizer H x →* MulAction.stabilizer G x.val :=
    { toFun := fun g => ⟨g.val.val, congrArg Subtype.val g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact isCyclic_of_injective hom (fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun a : MulAction.stabilizer G x.val => a.val) eq)))

theorem part_free {H : Subgroup G} {W : Set P.V}
    (pres : ∀ (g : H) {v}, v ∈ W → (g : G) • v ∈ W) (X : Complex W)
    (adjacent : ∀ ⦃x y⦄, X.graph.Adj x y → P.complex.graph.Adj x.val y.val) :
    let _ := P.partAction pres
    X.FreeEdges (G := H) := by
  dsimp only
  intro g x y adj hx hy
  exact Subtype.ext (P.freeEdges g.val (adjacent adj)
    (congrArg Subtype.val hx) (congrArg Subtype.val hy))

section Edge

variable (B : P.complex.EdgeBlock)

abbrev EdgeStab := MulAction.stabilizer G B

private theorem edgePiece_invariant (h : P.EdgeStab B) {v : P.V} (atV : P.complex.Incident B v) :
    P.complex.Incident B ((h : G) • v) := by
  have moved := P.smul_incident h.val atV
  rw [show h.val • B = B from h.property] at moved
  exact moved

@[instance_reducible] def edgePieceAction : MulAction (P.EdgeStab B) (P.complex.EdgePieceVertex B) :=
  P.partAction (P.edgePiece_invariant B)

local instance instMulActionSubtypeMemSubgroupEdgeStabEdgePieceVertexVComplex : MulAction (P.EdgeStab B) (P.complex.EdgePieceVertex B) := P.edgePieceAction B

theorem edgePiece_preserves : (P.complex.edgePiece B).Preserves (G := P.EdgeStab B) where
  edge := by
    rintro g x y ⟨adj, atB⟩
    refine ⟨P.preserves.edge g.val adj, ?_⟩
    change P.complex.block (g.val • P.complex.dart adj) = B
    rw [← P.smul_block, atB]
    exact g.property
  face := by
    rintro g x y z ⟨tri, atB⟩
    refine ⟨P.preserves.face g.val tri, ?_⟩
    change P.complex.block (g.val • P.complex.dart (P.complex.side tri)) = B
    rw [← P.smul_block, atB]
    exact g.property

local instance instMulActionSubtypeMemSubgroupEdgeStabOrderedFaceEdgePieceVertexVComplexEdgePiece : MulAction (P.EdgeStab B) (P.complex.edgePiece B).OrderedFace :=
  (P.complex.edgePiece B).faceAction (P.edgePiece_preserves B)

private def triangleBlock (t : P.Face) : P.complex.EdgeBlock :=
  P.complex.block (P.complex.dart (P.complex.side t.property))

private theorem triangleBlock_move (g : G) (t : P.Face) :
    P.triangleBlock (g • t) = g • P.triangleBlock t := rfl

private def edgeFace (t : P.Face) (atB : P.triangleBlock t = B) :
    (P.complex.edgePiece B).OrderedFace := by
  let f := t.property
  let a := P.complex.dart (P.complex.side f)
  let b := P.complex.dart (P.complex.side (P.complex.rotate f))
  let c := P.complex.dart (P.complex.side (P.complex.rotate (P.complex.rotate f)))
  have atA : P.complex.block a = B := atB
  have atB' := (P.complex.block_face f).symm.trans atA
  have atC := (P.complex.block_face (P.complex.rotate f)).symm.trans atB'
  exact ⟨(⟨_, a, atA, rfl⟩, ⟨_, b, atB', rfl⟩, ⟨_, c, atC, rfl⟩), f, atA⟩

def edgeFaceTransfer : FaceTransfer G (P.EdgeStab B) P.Face (P.complex.edgePiece B).OrderedFace where
  eligible := {t | P.triangleBlock t = B}
  stays g t ht := (P.triangleBlock_move g.val t).trans
    ((congrArg (g.val • ·) ht).trans g.property)
  transport g t atB moved := (congrArg (g • ·) atB).symm.trans
    ((P.triangleBlock_move g t).symm.trans moved)
  image t := P.edgeFace B t.val t.property
  onto := by
    rintro ⟨⟨x, y, z⟩, f, atB⟩
    exact ⟨⟨P.complex.ordered f, atB⟩, rfl⟩
  equivariant _ _ := rfl

noncomputable def edgeChild : ActionComplex (P.EdgeStab B) where
  V := P.complex.EdgePieceVertex B
  action := P.edgePieceAction B
  complex := P.complex.edgePiece B
  connected := P.complex.edgePiece_connected B
  exactness := P.complex.edgePiece_exact P.exactness B
  preserves := P.edgePiece_preserves B
  freeEdges := P.part_free (P.edgePiece_invariant B) _ (fun {_ _} h => h.1)
  cyclicVertices := P.part_cyclic (P.edgePiece_invariant B)
  finiteFaces := by
    let _ : Finite (FaceTransfer.Parent (G := G) (X := P.Face)) := P.finiteFaces
    exact (P.edgeFaceTransfer B).finite_child

end Edge

section Cone

variable (C : P.complex.ConeBlock)

abbrev ConeStab := MulAction.stabilizer G C

private theorem inCone_move (h : P.ConeStab C) {x y : P.V} (atC : P.complex.InCone C x y) :
    P.complex.InCone C ((h : G) • x) ((h : G) • y) := by
  obtain ⟨adj, inside⟩ := atC
  have moved := P.smul_coneIncident h.val inside
  rw [show h.val • C = C from h.property] at moved
  exact ⟨P.preserves.edge h.val adj, moved⟩

private theorem conePiece_invariant (h : P.ConeStab C) {v : P.V} (atV : ∃ w, P.complex.InCone C v w) :
    ∃ w, P.complex.InCone C ((h : G) • v) w := by
  obtain ⟨w, hw⟩ := atV
  exact ⟨(h : G) • w, P.inCone_move C h hw⟩

@[instance_reducible] def conePieceAction : MulAction (P.ConeStab C) (P.complex.ConeVertex C) :=
  P.partAction (P.conePiece_invariant C)

local instance instMulActionSubtypeMemSubgroupConeStabConeVertexVComplex : MulAction (P.ConeStab C) (P.complex.ConeVertex C) := P.conePieceAction C

theorem conePiece_preserves : (P.complex.conePiece C).Preserves (G := P.ConeStab C) where
  edge g _ _ h := P.inCone_move C g h
  face := by
    rintro g x y z ⟨tri, atC⟩
    refine ⟨P.preserves.face g.val tri, ?_⟩
    change P.complex.cone (g.val • P.complex.ordered tri) = C
    rw [← P.smul_cone, atC]
    exact g.property

local instance instMulActionSubtypeMemSubgroupConeStabOrderedFaceConeVertexVComplexConePiece : MulAction (P.ConeStab C) (P.complex.conePiece C).OrderedFace :=
  (P.complex.conePiece C).faceAction (P.conePiece_preserves C)

private def coneFace (f : P.Face) (atC : P.complex.cone f = C) :
    (P.complex.conePiece C).OrderedFace :=
  ⟨(⟨_, _, P.complex.side f.property, f, atC, Or.inl rfl⟩,
    ⟨_, _, P.complex.side (P.complex.rotate f.property), f, atC, Or.inr (Or.inl rfl)⟩,
    ⟨_, _, P.complex.side (P.complex.rotate (P.complex.rotate f.property)), f, atC, Or.inr (Or.inr rfl)⟩),
    f.property, atC⟩

def coneFaceTransfer : FaceTransfer G (P.ConeStab C) P.Face (P.complex.conePiece C).OrderedFace where
  eligible := {t | P.complex.cone t = C}
  stays g t ht := (P.smul_cone g.val t).symm.trans ((congrArg (g.val • ·) ht).trans g.property)
  transport g t atC moved := (congrArg (g • ·) atC).symm.trans ((P.smul_cone g t).trans moved)
  image t := P.coneFace C t.val t.property
  onto := by
    rintro ⟨⟨x, y, z⟩, f, atC⟩
    exact ⟨⟨P.complex.ordered f, atC⟩, rfl⟩
  equivariant _ _ := rfl

noncomputable def coneChild : ActionComplex (P.ConeStab C) where
  V := P.complex.ConeVertex C
  action := P.conePieceAction C
  complex := P.complex.conePiece C
  connected := P.complex.conePiece_connected C
  exactness := P.complex.conePiece_exact P.exactness C
  preserves := P.conePiece_preserves C
  freeEdges := P.part_free (P.conePiece_invariant C) _ (fun {_ _} h => h.1)
  cyclicVertices := P.part_cyclic (P.conePiece_invariant C)
  finiteFaces := by
    let _ : Finite (FaceTransfer.Parent (G := G) (X := P.Face)) := P.finiteFaces
    exact (P.coneFaceTransfer C).finite_child

end Cone
end WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex
