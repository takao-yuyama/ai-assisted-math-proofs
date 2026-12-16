import WellNestedMCFG.Words
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic

/-!
Words and their additive values.  A map on letters is extended to the free
monoid by summation; for `β = Fin d → ℤ` this is the map ψ in the manuscript.
Tuples are lists, with their arity recorded explicitly in subsequent definitions.
-/

namespace WellNestedWordProblem.MCFG

def value {α β : Type*} [AddCommMonoid β] (weight : α → β) (w : WellNestedMCFG.Word α) : β :=
  (w.map weight).sum

@[simp] theorem value_nil {α β : Type*} [AddCommMonoid β] (weight : α → β) :
    value weight [] = 0 := rfl

@[simp] theorem value_cons {α β : Type*} [AddCommMonoid β]
    (weight : α → β) (a : α) (w : WellNestedMCFG.Word α) :
    value weight (a :: w) = weight a + value weight w := rfl

@[simp] theorem value_append {α β : Type*} [AddCommMonoid β]
    (weight : α → β) (u v : WellNestedMCFG.Word α) :
    value weight (u ++ v) = value weight u + value weight v := by
  simp [value]

theorem value_perm {α β : Type*} [AddCommMonoid β]
    (weight : α → β) {u v : WellNestedMCFG.Word α} (h : u.Perm v) :
    value weight u = value weight v := (h.map weight).sum_eq

/-- Every additive homomorphism on words is determined by its single letters. -/
theorem hom_eq_value {α β : Type*} [AddCommMonoid β]
    (ψ : WellNestedMCFG.Word α → β) (h0 : ψ [] = 0)
    (hadd : ∀ u v, ψ (u ++ v) = ψ u + ψ v) (w : WellNestedMCFG.Word α) :
    ψ w = value (fun a => ψ [a]) w := by
  induction w with
  | nil => exact h0
  | cons a w ih =>
    change ψ ([a] ++ w) = ψ [a] + value (fun a => ψ [a]) w
    rw [hadd, ih]

@[simp] theorem value_flatten {α β : Type*} [AddCommMonoid β]
    (weight : α → β) (ws : WellNestedMCFG.Tuple α) :
    value weight ws.flatten = (ws.map (value weight)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih]

theorem value_flatten_twice {α β : Type*} [AddCommMonoid β]
    (weight : α → β) (args : List (WellNestedMCFG.Tuple α)) :
    value weight args.flatten.flatten = (args.map (fun ws => value weight ws.flatten)).sum := by
  induction args with
  | nil => rfl
  | cons ws args ih => simp only [List.flatten_cons, List.flatten_append, value_append,
      List.map_cons, List.sum_cons, ih]

def kernel {α β : Type*} [AddCommMonoid β] (weight : α → β) : WellNestedMCFG.Language α :=
  {w | value weight w = 0}

def minimalSubwords {α : Type*} (X : WellNestedMCFG.Language α) : WellNestedMCFG.Language α :=
  {u | u ∈ X ∧ ∀ v ∈ X, v.Sublist u → v = u}

def minimalNeutral {α β : Type*} [AddCommMonoid β]
    (weight : α → β) : WellNestedMCFG.Language α :=
  minimalSubwords {w | w ≠ [] ∧ value weight w = 0}

def representatives {α β : Type*} [AddCommMonoid β]
    (weight : α → β) (b : β) : WellNestedMCFG.Language α :=
  minimalSubwords {w | value weight w = b}

end WellNestedWordProblem.MCFG
