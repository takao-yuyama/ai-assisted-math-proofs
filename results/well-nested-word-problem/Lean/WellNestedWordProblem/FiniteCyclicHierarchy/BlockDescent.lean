import WellNestedWordProblem.FiniteCyclicHierarchy.BlockChildren

/-! A counterexample acting on a block tree lies in a stabilizer of a
block. The other vertex stabilizers and the edge stabilizers are cyclic. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

open WellNestedWordProblem.Classification SimpleGraph

private theorem bad_block_of_tree {G A B : Type} [Group G] [Group.FG G]
    [MulAction G A] [MulAction G B] {X : SimpleGraph (A ⊕ B)}
    (tree : X.IsTree) (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (act : let _ : MulAction G (A ⊕ B) := sumAction; WNPlane.TreeAction.Preserves G X)
    (left : ∀ a : A, IsCyclic (MulAction.stabilizer G a))
    (noLeft : ∀ a a' : A, ¬ X.Adj (.inl a) (.inl a'))
    (noRight : ∀ b b' : B, ¬ X.Adj (.inr b) (.inr b'))
    (bad : ¬ ∃ h, FiniteCyclicHierarchy G h) :
    ∃ b : B, Group.FG (MulAction.stabilizer G b) ∧
      ¬ ∃ h, FiniteCyclicHierarchy (MulAction.stabilizer G b) h := by
  let _ : MulAction G (A ⊕ B) := sumAction
  have noInversion (g : G) (x y : A ⊕ B) (edge : X.Adj x y) : g • x = y → g • y ≠ x := by
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact (noLeft a a' edge).elim
      | inr b =>
        intro same
        exact (Sum.inl_ne_inr (show Sum.inl (g • a) = Sum.inr b from same)).elim
    | inr b =>
      cases y with
      | inl a =>
        intro same
        exact (Sum.inr_ne_inl (show Sum.inr (g • b) = Sum.inl a from same)).elim
      | inr b' => exact (noRight b b' edge).elim
  have leftStab (a : A) : MulAction.stabilizer G (.inl a : A ⊕ B) = MulAction.stabilizer G a := by
    ext g
    change Sum.inl (g • a) = (Sum.inl a : A ⊕ B) ↔ g • a = a
    exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
  have rightStab (b : B) : MulAction.stabilizer G (.inr b : A ⊕ B) = MulAction.stabilizer G b := by
    ext g
    change Sum.inr (g • b) = (Sum.inr b : A ⊕ B) ↔ g • b = b
    exact ⟨Sum.inr.inj, congrArg Sum.inr⟩
  have cyclic (x y : A ⊕ B) (edge : X.Adj x y) :
      IsCyclic (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y : Subgroup G) := by
    rcases x with a | b
    · let _ : IsCyclic (MulAction.stabilizer G (.inl a : A ⊕ B)) := (leftStab a).symm ▸ left a
      exact Subgroup.isCyclic_of_le inf_le_left
    rcases y with a | b'
    · let _ : IsCyclic (MulAction.stabilizer G (.inl a : A ⊕ B)) := (leftStab a).symm ▸ left a
      exact Subgroup.isCyclic_of_le inf_le_right
    exact (noRight b b' edge).elim
  obtain ⟨x, fg, xBad⟩ := bad_stabilizer_of_tree tree act noInversion cyclic bad
  rcases x with a | b
  · rw [leftStab] at xBad
    let H := MulAction.stabilizer G a
    exact (xBad ⟨0, hierarchy_of_cyclic (torsionfree_preimage tf H.subtype H.subtype_injective)
      (left a)⟩).elim
  · rw [rightStab] at fg xBad
    exact ⟨b, fg, xBad⟩

variable {G : Type} [Group G] [Group.FG G] (P : ActionComplex G)

local instance instMulActionV_wNCyclicHierarchyBlockDescent : MulAction G P.V := P.action
local instance instMulActionEdgeBlockVComplex_wNCyclicHierarchyBlockDescent : MulAction G P.complex.EdgeBlock := P.edgeBlockAction
local instance instMulActionConeBlockVComplex_wNCyclicHierarchyBlockDescent : MulAction G P.complex.ConeBlock := P.coneBlockAction
local instance instMulActionSideEdgeVComplex_wNCyclicHierarchyBlockDescent : MulAction G P.complex.SideEdge := P.sideAction

theorem bad_edge_block (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ h, FiniteCyclicHierarchy G h) :
    ∃ B : P.complex.EdgeBlock, Group.FG (P.EdgeStab B) ∧
      ¬ ∃ h, FiniteCyclicHierarchy (P.EdgeStab B) h :=
  bad_block_of_tree (P.complex.edgeBlockGraph_tree P.connected P.exactness)
    tf P.edgeBlockGraph_preserves P.cyclicVertices (fun _ _ => id) (fun _ _ => id) bad

omit [Group.FG G] in
private theorem side_stabilizer_cyclic (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (e : P.complex.SideEdge) : IsCyclic (MulAction.stabilizer G e) := by
  obtain ⟨x, y, adj, rfl⟩ := P.complex.sideEdge_rep e
  have bottom : MulAction.stabilizer G (P.complex.sideEdge adj) = ⊥ := by
    ext g
    change g • P.complex.sideEdge adj = P.complex.sideEdge adj ↔ g = 1
    refine ⟨fun h => ?_, fun h => h.symm ▸ one_smul G _⟩
    have both : s(g • x, g • y) = s(x, y) := congrArg (fun v : P.complex.SideEdge => v.val) h
    rcases Sym2.eq_iff.mp both with ⟨a, b⟩ | ⟨a, b⟩
    · exact P.freeEdges g adj a b
    · exact (P.noInversion tf g x y adj a b).elim
  rw [bottom]
  infer_instance

theorem bad_cone_block (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ h, FiniteCyclicHierarchy G h)
    (single : ∀ a b : P.complex.graph.Dart, P.complex.block a = P.complex.block b) :
    ∃ C : P.complex.ConeBlock, Group.FG (P.ConeStab C) ∧
      ¬ ∃ h, FiniteCyclicHierarchy (P.ConeStab C) h :=
  bad_block_of_tree
    (P.complex.coneGraph_tree P.exactness (P.face_inhabited_of_no_hierarchy tf bad) single)
    tf P.coneGraph_preserves (P.side_stabilizer_cyclic tf) (fun _ _ => id) (fun _ _ => id) bad

end WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex.bad_cone_block
