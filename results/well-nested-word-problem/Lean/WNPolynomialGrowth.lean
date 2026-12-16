import WNPlaneNilpotent
import PolynomialGrowth.Gromov

/-! The classification, including finite groups, for every group of
polynomial growth with any finite monoid generating alphabet. -/
namespace WNPlane
open WellNestedMCFG
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)

attribute [local instance] projectInstance

theorem polynomial_growth_iff {X T : Type} [Group X]
    (pg : PolynomialGrowth.HasPolynomialGrowth X) {ev : T → X} (m : Marking ev) :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ IsVirtuallyFree X := by
  let _ : Group.FG X := fg_of_marking m
  exact virtually_nilpotent_iff ((PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent X).mp pg) m

theorem polynomial_growth_iff_vc {X T : Type} [Group X]
    (pg : PolynomialGrowth.HasPolynomialGrowth X) {ev : T → X} (m : Marking ev) :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ Group.IsVirtuallyCyclic X := by
  let _ : Group.FG X := fg_of_marking m
  exact virtually_nilpotent_iff_vc ((PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent X).mp pg) m

#print axioms polynomial_growth_iff
#print axioms polynomial_growth_iff_vc
end WNPlane
