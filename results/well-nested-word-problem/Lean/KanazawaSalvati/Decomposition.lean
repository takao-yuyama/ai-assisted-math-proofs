import KanazawaSalvati.Higman
import Lean.Elab.Tactic.Omega

/-!
An ordered partition of positions, represented by recursively interleaving
one part with the partition of its complement. This retains the order of
each part, unlike a permutation of the concatenation of the parts.
-/

namespace WellNestedWordProblem.MCFG

inductive Interleave {α : Type*} : WellNestedMCFG.Word α → WellNestedMCFG.Word α → WellNestedMCFG.Word α → Prop
  | nil : Interleave [] [] []
  | left (a : α) {u v w : WellNestedMCFG.Word α} (h : Interleave u v w) :
      Interleave (a :: u) v (a :: w)
  | right (a : α) {u v w : WellNestedMCFG.Word α} (h : Interleave u v w) :
      Interleave u (a :: v) (a :: w)

theorem sublist_interleave {α : Type*} {u w : WellNestedMCFG.Word α} (h : u.Sublist w) :
    ∃ v, Interleave u v w := by
  induction h with
  | slnil => exact ⟨[], .nil⟩
  | cons a h ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨a :: v, .right a hv⟩
  | cons_cons a h ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v, .left a hv⟩

theorem Interleave.length {α : Type*} {u v w : WellNestedMCFG.Word α} (h : Interleave u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left a h ih => simp only [List.length_cons]; omega
  | right a h ih => simp [ih, Nat.add_assoc]

theorem Interleave.value {α β : Type*} [AddCommMonoid β]
    (weight : α → β) {u v w : WellNestedMCFG.Word α} (h : Interleave u v w) :
    value weight w = value weight u + value weight v := by
  induction h with
  | nil => simp
  | left a h ih => simp [ih, add_assoc]
  | right a h ih => simp [ih, add_left_comm]

inductive Decomposition {α : Type*} (M : WellNestedMCFG.Language α) : WellNestedMCFG.Word α → Prop
  | empty : Decomposition M []
  | part {u v w : WellNestedMCFG.Word α} (hu : u ∈ M) (hv : Decomposition M v)
      (h : Interleave u v w) : Decomposition M w

theorem neutral_decomposition {α β : Type*} [Finite α] [AddCommGroup β]
    (weight : α → β) {w : WellNestedMCFG.Word α} (hw : value weight w = 0) :
    Decomposition (minimalNeutral weight) w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases he : w = []
    · subst w; exact .empty
    obtain ⟨u, hu, huw⟩ := exists_minimal_subword
      {z : WellNestedMCFG.Word α | z ≠ [] ∧ value weight z = 0} ⟨he, hw⟩
    obtain ⟨v, huv⟩ := sublist_interleave huw
    have hv : value weight v = 0 := by
      have hh := huv.value weight
      rw [hw, hu.1.2, zero_add] at hh
      exact hh.symm
    have hult : 0 < u.length := List.length_pos_iff.mpr hu.1.1
    have hvlt : v.length < n := by have := huv.length; omega
    exact .part hu (ih v.length hvlt hv rfl) huv

end WellNestedWordProblem.MCFG
