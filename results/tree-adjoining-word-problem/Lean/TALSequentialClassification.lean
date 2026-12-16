import ElementaryTAGSteps
import TALMonoidClassification

namespace TreeAdjoiningWordProblem.SequentialClassification
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningWordProblem.ElementaryTAGSteps (IsSequentialTAL)
variable {G T : Type} [GroupLaw G] {ev : T → G}

theorem isSequentialTAL_iff_isVirtuallyFree (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    IsSequentialTAL (fun w => read ev w = GroupLaw.one) ↔ MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G :=
  (TreeAdjoiningWordProblem.ElementaryTAGSteps.isSequentialTAL_iff_isTAL _).trans (TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isVirtuallyFree m)

theorem isSequentialTAL_iff_isContextFree (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    IsSequentialTAL (fun w => read ev w = GroupLaw.one) ↔ MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w = GroupLaw.one) :=
  (TreeAdjoiningWordProblem.ElementaryTAGSteps.isSequentialTAL_iff_isTAL _).trans (TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isContextFree m)

end TreeAdjoiningWordProblem.SequentialClassification
