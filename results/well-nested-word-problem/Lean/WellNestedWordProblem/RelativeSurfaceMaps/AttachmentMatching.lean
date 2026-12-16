import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

/-! A matching is an attaching forest whose components have at most
two vertices. Its quotient identifies only the stated pairs. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

structure AttachmentMatching (X V : Type) where
  child : X → V
  parent : X → V
  child_injective : Function.Injective child
  parent_injective : Function.Injective parent
  disjoint : ∀ i j, child i ≠ parent j

namespace AttachmentMatching

variable {X V : Type} (M : AttachmentMatching X V)

noncomputable def forest : AttachmentForest X V where
  child := M.child
  parent := M.parent
  child_injective := M.child_injective
  height v := open Classical in if v ∈ Set.range M.child then 1 else 0
  descends e := by
    classical
    have parent : M.parent e ∉ Set.range M.child := fun ⟨i,eq⟩ => M.disjoint i e eq
    have child : M.child e ∈ Set.range M.child := ⟨e,rfl⟩
    simp only [parent,child,ite_false,ite_true,Nat.zero_lt_one]

private theorem terminal_parent_val (e : X) :
    (M.forest.terminal (M.parent e)).val = M.parent e := by
  have unused : M.parent e ∉ Set.range M.forest.child := fun ⟨i,eq⟩ => M.disjoint i e eq
  exact congrArg Subtype.val (M.forest.terminal_root ⟨M.parent e,unused⟩)

private theorem terminal_child_val (e : X) :
    (M.forest.terminal (M.child e)).val = M.parent e :=
  (congrArg Subtype.val (M.forest.terminal_child e)).trans (M.terminal_parent_val e)

theorem terminal_cases {u v : V} (same : M.forest.terminal u = M.forest.terminal v) :
    u = v ∨ ∃ e : X, (u = M.child e ∧ v = M.parent e) ∨ (u = M.parent e ∧ v = M.child e) := by
  have val := congrArg Subtype.val same
  by_cases hu : u ∈ Set.range M.forest.child
  · obtain ⟨e,rfl⟩ := hu
    change (M.forest.terminal (M.child e)).val = _ at val
    rw [M.terminal_child_val] at val
    by_cases hv : v ∈ Set.range M.forest.child
    · obtain ⟨f,rfl⟩ := hv
      change _ = (M.forest.terminal (M.child f)).val at val
      rw [M.terminal_child_val] at val
      exact Or.inl (congrArg M.child (M.parent_injective val))
    · have original := congrArg Subtype.val (M.forest.terminal_root ⟨v,hv⟩)
      exact Or.inr ⟨e,Or.inl ⟨rfl,(val.trans original).symm⟩⟩
  · have original := congrArg Subtype.val (M.forest.terminal_root ⟨u,hu⟩)
    by_cases hv : v ∈ Set.range M.forest.child
    · obtain ⟨f,rfl⟩ := hv
      change _ = (M.forest.terminal (M.child f)).val at val
      rw [M.terminal_child_val] at val
      exact Or.inr ⟨f,Or.inr ⟨original.symm.trans val,rfl⟩⟩
    · exact Or.inl (original.symm.trans (val.trans (congrArg Subtype.val
        (M.forest.terminal_root ⟨v,hv⟩))))

/-- The quotient cannot identify vertices over the same old vertex
when every matched pair has two different projections. -/
theorem terminal_inj_on_fiber {Y : Type} (p : V → Y)
    (apart : ∀ e, p (M.child e) ≠ p (M.parent e))
    {u v : V} (joined : M.forest.terminal u = M.forest.terminal v) (site : p u = p v) :
    u = v := by
  rcases M.terminal_cases joined with eq | ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact eq
  · exact (apart e site).elim
  · exact (apart e site.symm).elim

end AttachmentMatching
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentMatching.terminal_cases
