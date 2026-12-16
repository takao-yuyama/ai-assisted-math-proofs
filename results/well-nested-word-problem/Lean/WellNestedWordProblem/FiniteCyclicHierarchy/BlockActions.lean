import Mathlib.Algebra.Group.Action.Sum
import WellNestedWordProblem.FiniteCyclicHierarchy.State
import WellNestedWordProblem.FiniteCyclicHierarchy.EdgeBlockTree
import WellNestedWordProblem.FiniteCyclicHierarchy.ConePieces

/-! The group action on a complex induces actions on both block
decompositions and their incidence trees. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex

variable {G : Type} [Group G] (P : ActionComplex G)

local instance instMulActionV_wNCyclicHierarchyBlockActions : MulAction G P.V := P.action
local instance instMulActionFace_wNCyclicHierarchyBlockActions : MulAction G P.Face := P.faceAction

@[instance_reducible] def dartAction : MulAction G P.complex.graph.Dart where
  smul g e := P.complex.dart (P.preserves.edge g e.adj)
  one_smul e := by ext <;> exact one_smul G _
  mul_smul g h e := by ext <;> exact mul_smul g h _

local instance instMulActionDartVGraphComplex_wNCyclicHierarchyBlockActions : MulAction G P.complex.graph.Dart := P.dartAction

@[instance_reducible] def sideAction : MulAction G P.complex.SideEdge where
  smul g e := ⟨Sym2.map (g • ·) e.val, by
    obtain ⟨x, y, adj, eq⟩ := P.complex.sideEdge_rep e
    rw [← eq]
    exact P.complex.graph.mem_edgeSet.mpr (P.preserves.edge g adj)⟩
  one_smul e := by
    apply Subtype.ext
    change Sym2.map ((1 : G) • ·) e.val = e.val
    simp only [one_smul, Sym2.map_id', id_eq]
  mul_smul g h e := by
    apply Subtype.ext
    change Sym2.map ((g * h) • ·) e.val = Sym2.map (g • ·) (Sym2.map (h • ·) e.val)
    simp only [mul_smul, Sym2.map_map, Function.comp_def]

local instance instMulActionSideEdgeVComplex_wNCyclicHierarchyBlockActions : MulAction G P.complex.SideEdge := P.sideAction

private theorem edgeStep_preserved (g : G) {a b : P.complex.graph.Dart}
    (h : P.complex.EdgeStep a b) : P.complex.EdgeStep (g • a) (g • b) := by
  rcases h with same | ⟨x, y, z, face, first, second⟩
  · exact Or.inl (congrArg (Sym2.map (g • ·)) same)
  · have side (e : P.complex.graph.Dart) (hit : P.complex.IsSide e x y z) :
        P.complex.IsSide (g • e) (g • x) (g • y) (g • z) := by
      rcases hit with left | mid | right
      · exact Or.inl (congrArg (Sym2.map (g • ·)) left)
      · exact Or.inr (Or.inl (congrArg (Sym2.map (g • ·)) mid))
      · exact Or.inr (Or.inr (congrArg (Sym2.map (g • ·)) right))
    exact Or.inr ⟨g • x, g • y, g • z, P.preserves.face g face, side a first, side b second⟩

@[instance_reducible] def edgeBlockAction : MulAction G P.complex.EdgeBlock where
  smul g := by
    apply Quotient.map (g • ·)
    intro a b h
    change Relation.EqvGen P.complex.EdgeStep a b at h
    change Relation.EqvGen P.complex.EdgeStep _ _
    induction h with
    | rel _ _ h => exact .rel _ _ (P.edgeStep_preserved g h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
  one_smul := by
    intro c
    induction c using Quotient.inductionOn with
    | _ e => exact congrArg P.complex.block (one_smul G e)
  mul_smul g h := by
    intro c
    induction c using Quotient.inductionOn with
    | _ e => exact congrArg P.complex.block (mul_smul g h e)

local instance instMulActionEdgeBlockVComplex_wNCyclicHierarchyBlockActions : MulAction G P.complex.EdgeBlock := P.edgeBlockAction

private theorem coneStep_preserved (g : G) {a b : P.Face}
    (h : P.complex.ConeStep a b) : P.complex.ConeStep (g • a) (g • b) := by
  cases h with
  | rotate => exact .rotate _
  | swap => exact .swap _
  | fan f h reaches =>
    let moves_link (x b : P.V) : P.complex.linkAway x b →g P.complex.linkAway (g • x) (g • b) :=
      { toFun := (g • ·)
        map_rel' := fun {_ _} ⟨left, right, tri⟩ => ⟨
          fun eq => left (by simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) eq),
          fun eq => right (by simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) eq),
          P.preserves.face g tri⟩ }
    exact .fan (P.preserves.face g f) (P.preserves.face g h) (reaches.map (moves_link _ _))

@[instance_reducible] def coneBlockAction : MulAction G P.complex.ConeBlock where
  smul g := by
    apply Quotient.map (g • ·)
    intro a b h
    change Relation.EqvGen P.complex.ConeStep a b at h
    change Relation.EqvGen P.complex.ConeStep _ _
    induction h with
    | rel _ _ h => exact .rel _ _ (P.coneStep_preserved g h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
  one_smul := by
    intro c
    induction c using Quotient.inductionOn with
    | _ f => exact congrArg P.complex.cone (one_smul G f)
  mul_smul g h := by
    intro c
    induction c using Quotient.inductionOn with
    | _ f => exact congrArg P.complex.cone (mul_smul g h f)

local instance instMulActionConeBlockVComplex_wNCyclicHierarchyBlockActions : MulAction G P.complex.ConeBlock := P.coneBlockAction

theorem smul_block (g : G) (e : P.complex.graph.Dart) :
    g • P.complex.block e = P.complex.block (g • e) := rfl

theorem smul_cone (g : G) (f : P.Face) :
    g • P.complex.cone f = P.complex.cone (g • f) := rfl

theorem smul_sideEdge (g : G) {x y : P.V} (adj : P.complex.graph.Adj x y) :
    g • P.complex.sideEdge adj = P.complex.sideEdge (P.preserves.edge g adj) := rfl

theorem smul_incident (g : G) {c : P.complex.EdgeBlock} {x : P.V}
    (h : P.complex.Incident c x) : P.complex.Incident (g • c) (g • x) := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨g • e, rfl, rfl⟩

theorem smul_coneIncident (g : G) {c : P.complex.ConeBlock} {e : P.complex.SideEdge}
    (h : P.complex.ConeIncident c e) : P.complex.ConeIncident (g • c) (g • e) := by
  obtain ⟨t, rfl, side⟩ := h
  refine ⟨g • t, rfl, ?_⟩
  rcases side with first | second | third
  · exact Or.inl (congrArg (Sym2.map (g • ·)) first)
  · exact Or.inr (Or.inl (congrArg (Sym2.map (g • ·)) second))
  · exact Or.inr (Or.inr (congrArg (Sym2.map (g • ·)) third))

@[instance_reducible] def sumAction {U V : Type} [MulAction G U] [MulAction G V] :
    MulAction G (U ⊕ V) where
  smul g := Sum.map (g • ·) (g • ·)
  one_smul := by rintro (u|v) <;> simp
  mul_smul g h := by rintro (u|v) <;> simp [mul_smul]

theorem edgeBlockGraph_preserves : let _ : MulAction G (P.V ⊕ P.complex.EdgeBlock) := sumAction
    WNPlane.TreeAction.Preserves G P.complex.edgeBlockGraph := by
  dsimp only
  rintro g (x|b) (y|c) h
  · exact h.elim
  · exact P.smul_incident g h
  · exact P.smul_incident g h
  · exact h.elim

theorem coneGraph_preserves : let _ : MulAction G (P.complex.SideEdge ⊕ P.complex.ConeBlock) := sumAction
    WNPlane.TreeAction.Preserves G P.complex.coneGraph := by
  dsimp only
  rintro g (e|b) (d|c) h
  · exact h.elim
  · exact P.smul_coneIncident g h
  · exact P.smul_coneIncident g h
  · exact h.elim

end WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex
