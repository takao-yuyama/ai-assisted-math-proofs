import CesaroCFL.Definitions
import Mathlib.Computability.ContextFreeGrammar

/-! The target statements for Comparator, using only definitions and Mathlib. -/

namespace CesaroCFL.Comparator

open Filter

theorem exists_isContextFree_and_not_hasCesaroDensity
    (α : Type) [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ L : Language α, L.IsContextFree ∧ ¬ HasCesaroDensity L := by
  sorry

theorem exists_isContextFree_liminf_eq_zero_and_limsup_eq_one
    (α : Type) [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ L : Language α, L.IsContextFree ∧
      liminf (cesaroMean L) atTop = 0 ∧ limsup (cesaroMean L) atTop = 1 := by
  sorry

theorem exists_isContextFree_and_not_hasCesaroDensity_binary :
    ∃ L : Language Bool, L.IsContextFree ∧ ¬ HasCesaroDensity L := by
  sorry

theorem exists_isContextFree_liminf_eq_zero_and_limsup_eq_one_binary :
    ∃ L : Language Bool, L.IsContextFree ∧
      liminf (cesaroMean L) atTop = 0 ∧ limsup (cesaroMean L) atTop = 1 := by
  sorry

end CesaroCFL.Comparator
