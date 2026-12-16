import WNClassificationResults
import WNElementaryKernel

/-! Intrinsic formulations. The group has a well-nested word problem if
it has one for some finite monoid marking. For a finitely generated
group this is equivalent to using every finite monoid marking. -/
namespace WellNestedWordProblem.Classification
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G Q : Type} [Group G] [Group Q]

def _root_.WellNestedWordProblem.HasWellNestedWordProblem (G : Type) [Group G] : Prop :=
  ∃ (T : Type) (ev : T→G), Nonempty (Marking ev) ∧ IsWellNestedMCFL {w | read ev w=1}

theorem _root_.WellNestedWordProblem.hasWellNestedWordProblem_iff_isWellNestedMCFL {T : Type} {ev : T→G} (m : Marking ev) :
    HasWellNestedWordProblem G ↔ IsWellNestedMCFL {w | read ev w=1} :=
  ⟨fun ⟨_,_,⟨o⟩,wp⟩ => (WNPlane.same_marking o m).mp wp,fun wp => ⟨T,ev,⟨m⟩,wp⟩⟩

theorem _root_.WellNestedWordProblem.hasWellNestedWordProblem_iff_forall_isWellNestedMCFL [Group.FG G] : HasWellNestedWordProblem G ↔
    ∀ (T : Type) (ev : T→G), Marking ev → IsWellNestedMCFL {w | read ev w=1} := by
  refine ⟨fun h _ _ m => (hasWellNestedWordProblem_iff_isWellNestedMCFL m).mp h,?_⟩
  obtain ⟨T,ev,⟨m⟩⟩ := WNPlane.fg_marking G
  exact fun h => (hasWellNestedWordProblem_iff_isWellNestedMCFL m).mpr (h T ev m)

theorem _root_.WellNestedWordProblem.hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup [Group.FG G] (free : ∃H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) : HasWellNestedWordProblem G :=
  hasWellNestedWordProblem_iff_forall_isWellNestedMCFL.mpr (fun _ _ m => WellNestedWordProblem.ClassificationResults.isWellNestedMCFL_of_exists_finiteIndex_and_isFreeGroup m free)

theorem hasWellNestedWordProblem_iff_exists_finiteIndex_and_isFreeGroup_of_hasPolynomialGrowth [Group.FG G] (growth : PolynomialGrowth.HasPolynomialGrowth G) :
    HasWellNestedWordProblem G ↔ ∃H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨_,_,⟨m⟩⟩ := WNPlane.fg_marking G
  exact (hasWellNestedWordProblem_iff_isWellNestedMCFL m).trans (WellNestedWordProblem.ClassificationResults.polynomial_growth m growth)

theorem classification_of_elementaryAmenable [Group.FG G] (elem : WellNestedWordProblem.ElementaryAmenable.ElementaryAmenable G) :
    (HasWellNestedWordProblem G ↔ ∃H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (HasWellNestedWordProblem G ↔ Group.IsVirtuallyCyclic G) := by
  obtain ⟨_,_,⟨m⟩⟩ := WNPlane.fg_marking G
  obtain ⟨fr,cy⟩ := WellNestedWordProblem.ClassificationResults.elementary_amenable m elem
  exact ⟨(hasWellNestedWordProblem_iff_isWellNestedMCFL m).trans fr,(hasWellNestedWordProblem_iff_isWellNestedMCFL m).trans cy⟩

theorem hasWellNestedWordProblem_iff_of_elementaryAmenable_ker [Group.FG G] (π : G→*Q) (sur : Function.Surjective π)
    (kernel : WellNestedWordProblem.ElementaryAmenable.ElementaryAmenable π.ker) (free : ∃J : Subgroup Q,J.FiniteIndex ∧ IsFreeGroup J) :
    HasWellNestedWordProblem G ↔ ∃H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨_,_,⟨m⟩⟩ := WNPlane.fg_marking G
  exact (hasWellNestedWordProblem_iff_isWellNestedMCFL m).trans (WellNestedWordProblem.ElementaryKernel.classification m π sur kernel free)

#print axioms hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup
#print axioms hasWellNestedWordProblem_iff_forall_isWellNestedMCFL
#print axioms hasWellNestedWordProblem_iff_of_elementaryAmenable_ker
end WellNestedWordProblem.Classification
