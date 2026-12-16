import MullerSchuppAction
import TreeFreeGroup

/-! The necessity direction of Muller–Schupp for a finite marking. -/
namespace MullerSchupp
open MullerSchupp.GroupComparisons MullerSchupp.CenterGeometry MullerSchupp.GrammarDifferences

theorem isVirtuallyFree_of_isContextFree {G T : Type} [GroupLaw G] {ev : T → G} (m : Marking ev)
    (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=GroupLaw.one)) :
    MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G := by
  obtain ⟨V,t,a,no,orbits,finite⟩ := MullerSchupp.Action.no_inversion_tree m cfl
  exact MullerSchupp.GroupTree.isVirtuallyFree_of_tree no orbits finite

end MullerSchupp
