import PureCFGProof
import PureCFGBounds
import TALMonoidClassification

namespace TreeAdjoiningWordProblem.PureTAGClassification
open TreeAdjoiningWordProblem (IsPureTAL)

theorem of_isContextFree {T : Type} {L : List T → Prop} (alphabet : List T) (all : ∀ t, t ∈ alphabet)
    (cf : MullerSchupp.CheckedPathLanguages.IsContextFree L) : IsPureTAL L := by
  obtain ⟨n,h,start,bounds,lang⟩ := TreeAdjoiningWordProblem.CFGrammarInput.exists_binary alphabet all cf
  obtain ⟨init,book,ok,stable,covers⟩ := TreeAdjoiningWordProblem.PureCFGBounds.book h alphabet bounds
  let g := TreeAdjoiningWordProblem.PureCFGCore.grammar alphabet start init book
  refine ⟨n,book.length,TreeAdjoiningWordProblem.PureCFGProof.rooted g,
    TreeAdjoiningWordProblem.PureCFGProof.rooted_pure (TreeAdjoiningWordProblem.PureCFGProof.grammar_pure alphabet start init book),
    TreeAdjoiningWordProblem.PureCFGProof.rooted_initial g,?_⟩
  intro w
  exact (TreeAdjoiningWordProblem.PureCFGProof.rooted_language g w).trans ((TreeAdjoiningWordProblem.PureCFGProof.language_iff ok stable covers w).trans (lang w).symm)

theorem isPureTAL_iff_isContextFree {G T : Type} [MullerSchupp.GroupComparisons.GroupLaw G] {ev : T → G}
    (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    IsPureTAL (fun w => MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one) ↔
      MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one) :=
  ⟨fun pure => (TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isContextFree m).mp (TreeAdjoiningWordProblem.PureCFGProof.isTAL_of_isPureTAL pure),
    of_isContextFree m.letters m.all⟩

theorem isPureTAL_iff_isVirtuallyFree {G T : Type} [MullerSchupp.GroupComparisons.GroupLaw G] {ev : T → G}
    (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    IsPureTAL (fun w => MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one) ↔
      MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G :=
  (isPureTAL_iff_isContextFree m).trans ((TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isContextFree m).symm.trans
    (TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isVirtuallyFree m))

end TreeAdjoiningWordProblem.PureTAGClassification
