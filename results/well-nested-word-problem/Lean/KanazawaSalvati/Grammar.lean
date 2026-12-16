import KanazawaSalvati.Words
import WellNestedMCFG.Grammar

/-! Additive neutrality for grammars used in the word-problem proof. -/

namespace WellNestedMCFG.Grammar

variable {α N : Type*}

/-- Every tuple derived by the grammar has weight zero. -/
def Neutral {β : Type*} [AddCommMonoid β] (G : Grammar α N) (weight : α → β) : Prop :=
  ∀ A ws, G.Derives A ws → WellNestedWordProblem.MCFG.value weight ws.flatten = 0

end WellNestedMCFG.Grammar
