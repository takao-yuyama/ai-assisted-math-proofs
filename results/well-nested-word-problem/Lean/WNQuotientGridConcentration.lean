import WNQuotientActionConcentration
import WNExchangeThresholdInduction

/-! Positive equations over the almost-action quotient need only the
exchange estimate on any fixed finite grid. Its counting constants may
depend on the grid chosen for a given signed degree. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WNPlane WNPlane.VirtualCentralizer WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open WellNestedWordProblem.Exchange.TorsionBall WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.ThresholdInduction WellNestedWordProblem.Exchange.DegreeStep
open WellNestedWordProblem.Exchange.Cells (GridLaw)
open WellNestedWordProblem.Exchange.Word (value)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem concentration_of_grid [Finite T] [Nonempty T] (e:T→G) (gen:Generating e) (mark:T) (one:e mark=1)
    (grid:GridLaw {w | value e w=1}) : ProductConcentration e (WellNestedWordProblem.Exchange.Radius.norm gen) := by
  apply WellNestedWordProblem.Exchange.TorsionFinite.concentration_of_thresholds
  apply all_degrees_of_reductions e (WellNestedWordProblem.Exchange.ThresholdBase.base_of_grid e mark one grid)
  intro d hd sg
  obtain ⟨g,k,D,step⟩ := lower_of_grid e mark one grid d hd sg
  exact ⟨g,k,D,_,4,by positivity,step⟩

def QuotientGridLaw (G:Type) [Group G] : Prop :=
  ∀(F K:Subgroup G),F.FG→∀n:F≤Subgroup.normalizer (K:Set G),Disjoint F K→
    (∀J:Subgroup G,J≤K→J.FG→Finite J)→∀(U:Type) [Finite U] [Nonempty U]
    (a:U→F⧸almost (action F K n)),GridLaw {w | value a w=1}

theorem finite_action_of_grid (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (grids:QuotientGridLaw G) : FiniteAction G :=
  finite_action_of_concentration m wp (fun F K fg n apart local_ U _ _ a gen mark one=>
    concentration_of_grid a gen mark one (grids F K fg n apart local_ U a))

#print axioms concentration_of_grid
#print axioms finite_action_of_grid
end WellNestedWordProblem.Quotient.PeriodicBank
