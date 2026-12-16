import WNQuotientAmbientGrid
import WNQuotientChartPositionsCensus

/-! The finite-image theorem for a finitely generated normalizer acting
on a locally finite subgroup, from the ambient well-nested word problem. -/
namespace WellNestedWordProblem.Quotient.FixedGrid
open WellNestedMCFG WNPlane WNPlane.VirtualCentralizer
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem ambient_grid (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) :
    WellNestedWordProblem.Quotient.PeriodicBank.QuotientGridLaw G :=
  ambient_grid_of_census WellNestedWordProblem.Quotient.ChartPositions.census m wp

theorem finite_action (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) : FiniteAction G :=
  WellNestedWordProblem.Quotient.PeriodicBank.finite_action_of_grid m wp (ambient_grid m wp)

#print axioms ambient_grid
#print axioms finite_action
end WellNestedWordProblem.Quotient.FixedGrid
