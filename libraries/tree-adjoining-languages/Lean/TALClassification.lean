import TreeAdjoiningEquivalence
import KSObstruction
import SubgroupPolynomial
import PolynomialHead
import PolynomialFree
import MullerSchuppWords

/-! Classification for an actual elementary tree-adjoining grammar over a
finite symmetric marking. Polynomial growth is used only for a subgroup
which itself inherits a tree-adjoining word problem. No general polynomial
growth theorem is required. -/
namespace TreeAdjoiningLanguages.Classification
open MullerSchupp.GroupComparisons (GroupLaw)
open TreeAdjoiningLanguages.ElementaryTAG MullerSchupp.CenterGeometry MullerSchupp.GrammarDifferences MullerSchupp.HeadLanguage
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages MullerSchupp.VirtuallyFreeWords
variable {G T : Type} [GroupLaw G] {ev : T → G}
local notation "𝟙" => GroupLaw.one

theorem witness : TreeAdjoiningLanguages.HeadNecessity.NoDecomposition := by
  intro j
  simpa only [TreeAdjoiningLanguages.KSObstruction.word_length] using TreeAdjoiningLanguages.KSObstruction.word_has_no_two_decomposition j

theorem cyclic_polynomial_subgroup (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙))
    (V : Subgroup G) (growth : TreeAdjoiningLanguages.OrdinaryDifferenceGrowth.OrdinaryGrowth V.mem) :
    VirtuallyCyclic V.mem := by
  obtain ⟨xs,spans,D,d,bound⟩ := growth
  let mark := TreeAdjoiningLanguages.MarkedHeadTransfer.marking xs (𝟙 : TreeAdjoiningLanguages.MarkedHeadTransfer.Carrier xs)
  have restricted := TreeAdjoiningLanguages.MarkedHeadTransfer.subgroup_head m tal xs (𝟙 : TreeAdjoiningLanguages.MarkedHeadTransfer.Carrier xs)
  have poly := TreeAdjoiningLanguages.SubgroupPolynomial.poly_mark bound
  have cfg := TreeAdjoiningLanguages.PolynomialHead.cfl witness mark restricted ⟨D,d,poly⟩
  have free := MullerSchupp.isVirtuallyFree_of_isContextFree mark cfg
  exact TreeAdjoiningLanguages.SubgroupPolynomial.lift_vc spans (TreeAdjoiningLanguages.PolynomialFree.virtually_cyclic mark ⟨D,d,poly⟩ free)

theorem isTAL_iff_isContextFree (m : Marking ev) :
    IsTAL (fun w => read ev w=𝟙) ↔ IsContextFree (fun w => read ev w=𝟙) := by
  rw [TreeAdjoiningLanguages.Equivalence.isTAL_iff_isHeadLanguage m.letters m.all]
  exact ⟨fun tal => (TreeAdjoiningLanguages.HeadNecessity.head_iff_cfl_of_polynomial_cyclic witness
    (cyclic_polynomial_subgroup m tal) m).mp tal,MullerSchupp.HeadLanguage.of_isContextFree⟩

theorem isTAL_iff_isVirtuallyFree (m : Marking ev) :
    IsTAL (fun w => read ev w=𝟙) ↔ IsVirtuallyFree G := by
  refine ⟨fun tal => MullerSchupp.isVirtuallyFree_of_isContextFree m ((isTAL_iff_isContextFree m).mp tal),?_⟩
  intro vf
  exact (TreeAdjoiningLanguages.Equivalence.isTAL_iff_isHeadLanguage m.letters m.all _).mpr
    (isHeadLanguage_of_isVirtuallyFree ev m.letters m.all vf)

end TreeAdjoiningLanguages.Classification
