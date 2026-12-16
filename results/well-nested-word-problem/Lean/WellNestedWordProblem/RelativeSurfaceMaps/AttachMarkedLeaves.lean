import WNBassCyclicAttachments

/-! Adjoin equivariant leaves to a tree action. The stabilizer of a
new edge is exactly the stabilizer of its leaf. -/

namespace MullerSchupp.GroupTree.Leaves

open WNPlane.FreeFactors WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V}
variable (a : Action G V t) (at_ : P → V)

/-- Adjoin one leaf at the prescribed vertex for every element of P. -/
def tree (t : Rooted V) (at_ : P → V) : Rooted (V ⊕ P) where
  root := .inl t.root
  parent := Sum.elim (.inl ∘ t.parent) (.inl ∘ at_)
  height := Sum.elim t.height (fun p => t.height (at_ p) + 1)
  root_zero := t.root_zero
  zero_root := by
    rintro (v|p) zero
    · exact congrArg Sum.inl (t.zero_root v zero)
    · exact (Nat.succ_ne_zero _ zero).elim
  lower := by
    rintro (v|p) ne
    · exact t.lower v (fun eq => ne (congrArg Sum.inl eq))
    · rfl

@[simp] theorem same_adjacency {x y : V} :
    (tree t at_).Adj (.inl x) (.inl y) ↔ t.Adj x y := by
  simp [Rooted.Adj,tree]

theorem adjacent_leaf {x : V} {p : P} :
    (tree t at_).Adj (.inl x) (.inr p) ↔ at_ p = x := by
  simp [Rooted.Adj,tree]

theorem leaf_adjacent {x : V} {p : P} :
    (tree t at_).Adj (.inr p) (.inl x) ↔ at_ p = x := by
  simp [Rooted.Adj,tree]

theorem not_adjacent_leaves {p q : P} :
    ¬ (tree t at_).Adj (.inr p) (.inr q) := by
  simp [Rooted.Adj,tree]

variable (compat : ∀ (g : G) (p : P), at_ (g • p) = a.act g (at_ p))

def action : Action G (V ⊕ P) (tree t at_) where
  act g := Sum.elim (.inl ∘ a.act g) (fun p => .inr (g • p))
  unit := by
    rintro (v|p)
    · exact congrArg Sum.inl (a.unit v)
    · exact congrArg Sum.inr (one_smul G p)
  mul := by
    rintro g h (v|p)
    · exact congrArg Sum.inl (a.mul g h v)
    · exact congrArg Sum.inr (mul_smul g h p)
  edge := by
    rintro g (x|p) (y|q) adj
    · exact (same_adjacency at_).mpr (a.edge g ((same_adjacency at_).mp adj))
    · exact (adjacent_leaf at_).mpr ((compat g q).trans
        (congrArg (a.act g) ((adjacent_leaf at_).mp adj)))
    · exact (leaf_adjacent at_).mpr ((compat g p).trans
        (congrArg (a.act g) ((leaf_adjacent at_).mp adj)))
    · exact (not_adjacent_leaves at_ adj).elim

variable {a}

theorem no_inversion (no : NoInversion a) : NoInversion (action a at_ compat) := by
  rintro g (x|p) (y|q) adj xy yx
  · exact no _ _ _ ((same_adjacency at_).mp adj) (Sum.inl.inj xy) (Sum.inl.inj yx)
  · change Sum.inl (a.act g x) = Sum.inr q at xy
    cases xy
  · change Sum.inr (g • p) = Sum.inl y at xy
    cases xy
  · exact not_adjacent_leaves at_ adj

@[simp] theorem fix_old (x : V) :
    Fix (action a at_ compat) (.inl x) = Fix a x := by
  ext g
  change (Sum.inl (a.act g x) : V ⊕ P) = .inl x ↔ a.act g x = x
  simp

@[simp] theorem fix_leaf (p : P) :
    Fix (action a at_ compat) (.inr p) = MulAction.stabilizer G p := by
  ext g
  change (Sum.inr (g • p) : V ⊕ P) = .inr p ↔ g • p = p
  simp

def newEdge (p : P) : Edge (tree t at_) := ⟨.inl (at_ p), .inr p, (adjacent_leaf at_).mpr rfl⟩

/-- The added edge has stabilizer equal to the new leaf group. -/
theorem new_rim (p : P) : Rim (a := action a at_ compat) (newEdge at_ p) = MulAction.stabilizer G p := by
  change Fix (action a at_ compat) (.inl (at_ p)) ⊓ Fix (action a at_ compat) (.inr p) = _
  rw [fix_old,fix_leaf,inf_eq_right]
  intro g hg
  change g • p = p at hg
  change a.act g (at_ p) = at_ p
  rw [← compat,hg]

#print axioms no_inversion
#print axioms new_rim
end MullerSchupp.GroupTree.Leaves
