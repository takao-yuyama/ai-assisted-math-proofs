import TALClassification
import MonoidWordMarking

namespace TreeAdjoiningLanguages.MonoidClassification

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.ElementaryTAG (IsTAL)

/-- Word problems over arbitrary finite monoid generating alphabets. -/
theorem isTAL_iff_isVirtuallyFree {G T : Type} [GroupLaw G] {ev : T → G}
    (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    IsTAL (fun w => read ev w = GroupLaw.one) ↔ MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G :=
  (TreeAdjoiningLanguages.MonoidWordMarking.signed_tal m).trans
    (TreeAdjoiningLanguages.Classification.isTAL_iff_isVirtuallyFree (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize m))

theorem isTAL_iff_isContextFree {G T : Type} [GroupLaw G] {ev : T → G} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) :
    IsTAL (fun w => read ev w = GroupLaw.one) ↔
    MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w = GroupLaw.one) := by
  constructor
  · intro tal
    have signed := (TreeAdjoiningLanguages.Classification.isTAL_iff_isContextFree (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize m)).mp
      ((TreeAdjoiningLanguages.MonoidWordMarking.signed_tal m).mp tal)
    have pull := TreeAdjoiningLanguages.CFAlphabetImage.preimage signed (fun t : T => (t,false))
    apply MullerSchupp.CheckedPathLanguages.isContextFree_congr _ pull
    intro w
    have eq : read (MullerSchupp.FreeWordProblem.letter ev) (w.map (fun t => (t,false))) = read ev w := by
      induction w with
      | nil => rfl
      | cons t w ih => exact congrArg (GroupLaw.mul (ev t)) ih
    exact Iff.of_eq (congrArg (· = GroupLaw.one) eq)
  · exact fun cf => (TreeAdjoiningLanguages.Equivalence.isTAL_iff_isHeadLanguage m.letters m.all _).mpr (MullerSchupp.HeadLanguage.of_isContextFree cf)

end TreeAdjoiningLanguages.MonoidClassification
