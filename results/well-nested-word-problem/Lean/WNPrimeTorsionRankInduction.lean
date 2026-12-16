import WellNestedWordProblem.CubicalGeometry.FilledRankInduction
import WNPrimeTorsionSingleEdgeReduction

/-! Finite cubical rank is available from the original finite
cell family. The rank induction leaves only the single-edge
virtual special combination as input to prime-torsion separation. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section

theorem prime_detection_from_filled_rank (fill : SpecialModelFilling) (combine : AlmostMalnormalTreeCombination) :
    PrimeDetectionAfterCubicalFilling := by
  intro G A gLaw aLaw s ds L π sur hyp images loops embed flag cliques i a image prime
  let Quo :=  G⧸π.ker
  let _ : GroupLaw Quo := WNPlane.projectLaw _
  let equiv : Quo≃*A := QuotientGroup.quotientKerEquivOfSurjective π sur
  let d := L.cells.sup Finset.card
  let geo := filledSquareGeometryOfFlag ds π.ker embed flag (cliques 2)
  obtain ⟨T,ev,m,C,hyperbolic⟩ := filled_kernel_quotient_hyperbolic_marking π sur hyp
  obtain ⟨⟨N,detect⟩,_⟩ := filled_rank_gives_cover_and_model fill combine d
    ds π.ker loops L geo embed (finite_filled_cell_images_in_kernel_quotient π sur images)
    (filled_ambient_clique_rank_bounded ds π.ker L flag) m C hyperbolic
  let M := FiniteIndexNormalSubgroup.ofSubgroup (N.toSubgroup.comap equiv.symm.toMonoidHom)
  refine ⟨M,fun mem=>?_⟩
  obtain ⟨g,atCell,reads⟩ := image
  have eq : equiv.symm a=QuotientGroup.mk' π.ker g := equiv.symm_apply_eq.mpr reads.symm
  have inImage : equiv.symm a∈(stabilizer i.val).map (QuotientGroup.mk' π.ker) := ⟨g,atCell,eq.symm⟩
  have equal := detect i.val (L.good i.val i.property) (equiv.symm a) inImage mem
  have one : a=1 := equiv.symm.injective (equal.trans equiv.symm.map_one.symm)
  rw [one,orderOf_one] at prime
  exact Nat.not_prime_one prime

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.MalnormalSpecialQuotients WNPlane
attribute [local instance] WNPlane.projectInstance

theorem prime_torsion_of_single_edge_combination {G T : Type} [Group G] {ev : T→G}
    (single : AlmostMalnormalSingleEdgeCombination)
    (m : MullerSchupp.CenterGeometry.Marking ev) (wp : HasWellNestedWordProblem G) : PrimeTorsionSeparation m := by
  have combine : AlmostMalnormalTreeCombination := tree_combination_from_single_edge single
  have fill : SpecialFillingForMarkedModels := marked_model_fillings_of_almost_malnormal_combination combine
  have special : SpecialModelFilling := special_model_filling_of_finite_models (special_filling_of_marked_models fill)
  exact prime_torsion_of_filled_models fill (prime_detection_from_filled_rank special combine) m wp

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.prime_torsion_of_single_edge_combination
