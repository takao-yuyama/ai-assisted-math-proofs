import WNPrimeTorsionFillingApplication
import WellNestedWordProblem.MalnormalSpecialQuotients.OneEdgeCombination

/-! In the prime-order application, tree combination is needed
only for a splitting with one geometric edge orbit. -/
namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.MalnormalSpecialQuotients WNPlane
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

theorem prime_torsion_using_single_edge_combination {G T : Type} [Group G] {ev : T→G}
    (combine : AlmostMalnormalSingleEdgeCombination) (detect : PrimeDetectionAfterCubicalFilling)
    (m : Marking ev) (wp : HasWellNestedWordProblem G) : PrimeTorsionSeparation m :=
  prime_torsion_using_tree_combination (tree_combination_from_single_edge combine) detect m wp

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.prime_torsion_using_single_edge_combination
