import MonoidWordMarking

namespace TreeAdjoiningWordProblem

/-- The words that evaluate to the identity under a marking. -/
def wordProblem {G X : Type} [MullerSchupp.GroupComparisons.GroupLaw G] (ev : X → G) : List X → Prop :=
  fun w => MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one

end TreeAdjoiningWordProblem
