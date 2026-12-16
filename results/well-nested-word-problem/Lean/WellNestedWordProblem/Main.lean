import WellNestedWordProblem.FiniteCyclicHierarchy.ClassificationCompletion

namespace WellNestedWordProblem

/-- A finitely generated group has a well-nested multiple context-free word
problem exactly when it has a free subgroup of finite index. -/
theorem hasWellNestedWordProblem_iff_exists_finiteIndex_and_isFreeGroup
    {G : Type} [Group G] [Group.FG G] :
    WellNestedWordProblem.HasWellNestedWordProblem G ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H :=
  WellNestedWordProblem.Classification.hasWellNestedWordProblem_iff_exists_finiteIndex_and_isFreeGroup

end WellNestedWordProblem
