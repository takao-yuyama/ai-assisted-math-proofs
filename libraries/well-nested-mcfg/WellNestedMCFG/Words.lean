import Mathlib.Data.List.Basic

/-! Words, tuples of words, and languages for finite MCFGs. -/

namespace WellNestedMCFG

abbrev Word (α : Type*) := List α
abbrev Tuple (α : Type*) := List (Word α)
abbrev Language (α : Type*) := Set (Word α)
end WellNestedMCFG
