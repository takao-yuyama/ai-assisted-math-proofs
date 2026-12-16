import WNParikhGrammar
import WNBoundedSlices
import WNPlaneTransport

/-! The exponent tuples of any fixed product of powers with value one
form a semilinear set. Even elements of finite order and identity letters
can occur among the bases. -/
namespace WellNestedWordProblem.BoundedSlices
open WellNestedMCFG
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)

theorem exponent_semilinear {L : Language (Fin n)} (h : IsWellNestedMCFL L) :
    IsSemilinearSet {x : Fin n → Nat | blocks x ∈ L} := by
  rw [← exponent_image L]
  exact WellNestedWordProblem.ParikhGrammar.semilinear_of_wellNested (sorted_slice h) unitVector

theorem word_problem_exponents {G T : Type} [GroupLaw G] {ev : T → G}
    (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) (h : IsWellNestedMCFL {w | read ev w = GroupLaw.one})
    (val : Fin n → G) :
    IsSemilinearSet {x : Fin n → Nat | read val (blocks x) = GroupLaw.one} :=
  exponent_semilinear (WNPlane.word_problem_pull m (List.finRange n) List.mem_finRange val h)

#print axioms word_problem_exponents
end WellNestedWordProblem.BoundedSlices
