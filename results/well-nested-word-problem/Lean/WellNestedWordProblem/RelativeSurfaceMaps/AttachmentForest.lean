import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.NatCard

/-! Orient the attachments in a forest towards roots. The quotient that
identifies both ends of every attachment is represented by the roots.
This counts identifications also when several edges meet at a vertex. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

/-- Oriented edges of an attachment forest. Descending towards a parent
terminates, and a vertex is the child of at most one edge. -/
structure AttachmentForest (X V : Type) where
  child : X → V
  parent : X → V
  child_injective : Function.Injective child
  height : V → ℕ
  descends : ∀ e, height (parent e) < height (child e)

namespace AttachmentForest

variable {X V : Type} (A : AttachmentForest X V)

abbrev Root := {v : V // v ∉ Set.range A.child}

noncomputable def terminal (v : V) : A.Root := open Classical in
  if h : v ∈ Set.range A.child then
    terminal (A.parent h.choose)
  else
    ⟨v,h⟩
termination_by A.height v
decreasing_by
  exact (A.descends h.choose).trans_eq (congrArg A.height h.choose_spec)

theorem terminal_child (e : X) : A.terminal (A.child e) = A.terminal (A.parent e) := by
  have h : A.child e ∈ Set.range A.child := ⟨e,rfl⟩
  rw [terminal,dite_eq_left h]
  exact congrArg (A.terminal ∘ A.parent) (A.child_injective h.choose_spec)

theorem terminal_root (v : A.Root) : A.terminal v.val = v := by
  rw [terminal,dite_eq_right v.property]

theorem terminal_height (v : V) : A.height (A.terminal v).val ≤ A.height v := by
  by_cases h : v ∈ Set.range A.child
  · obtain ⟨e,he⟩ := h
    rw [← he,A.terminal_child]
    exact (terminal_height (A.parent e)).trans (A.descends e).le
  · rw [A.terminal_root (⟨v,h⟩ : A.Root)]
termination_by A.height v
decreasing_by exact (A.descends e).trans_eq (congrArg A.height he)

theorem terminal_child_height (e : X) :
    A.height (A.terminal (A.child e)).val < A.height (A.child e) := by
  rw [A.terminal_child]
  exact (A.terminal_height (A.parent e)).trans_lt (A.descends e)

def Rel (u v : V) : Prop := ∃ x : X, A.child x = u ∧ A.parent x = v

theorem terminal_quot (v : V) :
    Quot.mk A.Rel (A.terminal v).val = Quot.mk A.Rel v := by
  by_cases h : v ∈ Set.range A.child
  · obtain ⟨e,he⟩ := h
    rw [← he,A.terminal_child]
    exact (terminal_quot (A.parent e)).trans (Quot.sound ⟨e,rfl,rfl⟩).symm
  · rw [A.terminal_root (⟨v,h⟩ : A.Root)]
termination_by A.height v
decreasing_by exact (A.descends e).trans_eq (congrArg A.height he)

/-- The actual vertex identification quotient has one element for
each root of the attaching forest. -/
noncomputable def quotientEquiv : Quot A.Rel ≃ A.Root where
  toFun := Quot.lift A.terminal (by rintro _ _ ⟨e,rfl,rfl⟩; exact A.terminal_child e)
  invFun v := Quot.mk A.Rel v.val
  left_inv := by intro v; induction v using Quot.ind; exact A.terminal_quot _
  right_inv := A.terminal_root

theorem card_root_add [Finite V] : Nat.card A.Root + Nat.card X = Nat.card V := by
  classical
  let _ : Finite X := Finite.of_injective A.child A.child_injective
  let entry : X ≃ Set.range A.child := Equiv.ofInjective A.child A.child_injective
  let split := Equiv.sumCompl (fun v => v ∈ Set.range A.child)
  have count := Nat.card_congr ((entry.sumCongr (Equiv.refl (A.Root))).trans split)
  rw [Nat.card_sum] at count
  omega

theorem card_quotient_add [Finite V] : Nat.card (Quot A.Rel) + Nat.card X = Nat.card V :=
  (congrArg (fun n => n + Nat.card X) (Nat.card_congr A.quotientEquiv)).trans A.card_root_add

end AttachmentForest
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.quotientEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.card_quotient_add
