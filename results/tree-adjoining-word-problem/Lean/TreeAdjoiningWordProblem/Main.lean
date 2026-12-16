import TreeAdjoiningWordProblem.Definitions
import PureTAGClassification
import TALSequentialClassification

namespace TreeAdjoiningWordProblem

/-- Over any finite monoid generating alphabet, the word problem is generated
by an unconstrained tree-adjoining grammar exactly when the group is virtually free. -/
theorem isPureTAL_wordProblem_iff_isVirtuallyFree {G X : Type} [MullerSchupp.GroupComparisons.GroupLaw G]
    {ev : X → G} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    TreeAdjoiningWordProblem.IsPureTAL (wordProblem ev) ↔ MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G :=
  TreeAdjoiningWordProblem.PureTAGClassification.isPureTAL_iff_isVirtuallyFree m

end TreeAdjoiningWordProblem
