import TAGToHead
import HeadToTAG
import HeadNecessity

namespace TreeAdjoiningLanguages.Equivalence
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.HeadLanguage TreeAdjoiningLanguages.ElementaryTAG MullerSchupp.CenterGeometry MullerSchupp.GrammarDifferences

theorem isTAL_iff_isHeadLanguage {T : Type} (letters : List T) (all : ∀ t, t ∈ letters) (L : List T → Prop) :
    IsTAL L ↔ IsHeadLanguage L := ⟨TreeAdjoiningLanguages.TAGToHead.of_tag,fun h => TreeAdjoiningLanguages.HeadToTAG.of_head h letters all⟩

theorem isTAL_iff_isContextFree_of_kleinerTheorem {G T : Type} [GroupLaw G] {ev : T → G}
    (no : TreeAdjoiningLanguages.HeadNecessity.NoDecomposition) (kleiner : TreeAdjoiningLanguages.OneSideStructure.KleinerTheorem G) (m : Marking ev) :
    IsTAL (fun w => read ev w=GroupLaw.one) ↔ MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=GroupLaw.one) :=
  (isTAL_iff_isHeadLanguage m.letters m.all _).trans (TreeAdjoiningLanguages.HeadNecessity.head_iff_cfl no kleiner m)

theorem isTAL_iff_isContextFree_of_gromovTheorem {G T : Type} [GroupLaw G] {ev : T → G}
    (no : TreeAdjoiningLanguages.HeadNecessity.NoDecomposition) (gromov : TreeAdjoiningLanguages.OrdinaryOneSide.GromovTheorem G) (m : Marking ev) :
    IsTAL (fun w => read ev w=GroupLaw.one) ↔ MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=GroupLaw.one) :=
  (isTAL_iff_isHeadLanguage m.letters m.all _).trans (TreeAdjoiningLanguages.HeadNecessity.head_iff_cfl_of_ordinary_gromov no gromov m)

end TreeAdjoiningLanguages.Equivalence
