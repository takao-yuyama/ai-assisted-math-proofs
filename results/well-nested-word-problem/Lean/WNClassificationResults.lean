import WNLocallyFiniteExtensions
import WNPolynomialGrowth
import WNSolvableGrowth
import WNElementaryDefinition

/-! Completed classification statements, with the ordinary Mathlib definitions
of a free group and finite index. The general converse is not assumed. -/
namespace WellNestedWordProblem.ClassificationResults
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G Q T : Type} [Group G] [Group Q]

theorem isWellNestedMCFL_of_exists_finiteIndex_and_isFreeGroup {ev : T→G} (m : Marking ev)
    (free : ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) :
    IsWellNestedMCFL {w | read ev w=1} :=
  WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr free)

theorem polynomial_growth {ev : T→G} (m : Marking ev) (growth : PolynomialGrowth.HasPolynomialGrowth G) :
    IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H :=
  (WNPlane.polynomial_growth_iff growth m).trans (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G)

theorem locally_finite_kernel {ev : T→G} (m : Marking ev) (π : G→*Q) (sur : Function.Surjective π)
    (loc : ∀ J : Subgroup G,J≤π.ker → J.FG → Finite J)
    (freeQuotient : ∃ J : Subgroup Q,J.FiniteIndex ∧ IsFreeGroup J) :
    (IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (IsWellNestedMCFL {w | read ev w=1} ↔ Finite π.ker) := by
  have q := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup Q).mpr freeQuotient
  exact ⟨(WellNestedWordProblem.LocallyFiniteExtensions.classification m π sur loc q).trans (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G),
    WellNestedWordProblem.LocallyFiniteExtensions.iff_finite_kernel m π sur loc q⟩

theorem virtually_solvable {ev : T→G} (m : Marking ev)
    (virt : ∃ H : Subgroup G,H.FiniteIndex ∧ Group.IsSolvable H) :
    (IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (IsWellNestedMCFL {w | read ev w=1} ↔ Group.IsVirtuallyCyclic G) :=
  WellNestedWordProblem.SolvableGrowth.classification m virt

theorem elementary_amenable {ev : T→G} (m : Marking ev)
    (elementary : WellNestedWordProblem.ElementaryAmenable.ElementaryAmenable G) :
    (IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (IsWellNestedMCFL {w | read ev w=1} ↔ Group.IsVirtuallyCyclic G) :=
  WellNestedWordProblem.ElementaryAmenable.day_classification m elementary

#print axioms virtually_solvable
#print axioms elementary_amenable
#print axioms isWellNestedMCFL_of_exists_finiteIndex_and_isFreeGroup
#print axioms polynomial_growth
#print axioms locally_finite_kernel
end WellNestedWordProblem.ClassificationResults
