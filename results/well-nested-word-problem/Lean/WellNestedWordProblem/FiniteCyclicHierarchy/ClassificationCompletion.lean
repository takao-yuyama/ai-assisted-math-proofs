import WellNestedWordProblem.FiniteCyclicHierarchy.Existence
import WNPrimeTorsionPrincipalDualCompletion
import WellNestedWordProblem.RelativeSurfaceMaps.Existence
import WNGeometryGrammarNoGlobalCut

/-! The classification for finitely generated groups. -/

namespace WellNestedWordProblem.Classification

open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.RelativeSurfaceMaps
attribute [local instance] WNPlane.projectInstance

theorem classification_of_boundary_no_global_cut_points
    {G T : Type} [Group G] [Group.FG G] {ev : T → G}
    (m : Marking ev) (noCut : OneEndedBoundaryHasNoGlobalCutPoints) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H :=
  classification_of_hierarchy_and_boundary m FiniteCyclicHierarchy.exists_of_fourPoint_of_torsionFree
    WellNestedWordProblem.RelativeSurfaceMaps.Relative.nonempty_admissible_of_not_hasFreeSplitting noCut

/-- A torsion-free rigid leaf with a well-nested word problem is
excluded by local connectivity and the annulus splitting. -/
theorem rigid_hierarchy_obstruction_of_well_nested_word_problem : RigidHierarchyObstruction := by
  intro G _ _ tf wp bad ind unsplit
  let _ : Infinite G := by
    by_contra! finite
    let _ := finite
    exact bad ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp WNPlane.finite_free)
  obtain ⟨T, ev, ⟨mm⟩⟩ := WNPlane.fg_marking G
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  have gram := (hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp
  obtain ⟨C, hyp⟩ := (geometric_conclusions m gram).1
  have one := WellNestedWordProblem.BassSerre.one_ended_of_indecomposable m tf ind bad
  let _ := locally_connected_of_uncut m C hyp one
    (no_global_cut_of_well_nested_word_problem m gram one tf bad)
  apply unsplit
  by_cases someThree : ∃ b : G, Function.Injective (fun z : ℤ => b ^ z) ∧ ThreeRelativeEnds m b
  · obtain ⟨b, live, three⟩ := someThree
    exact cyclicSplitting_of_three_relative_ends m C hyp tf one b live three
  · obtain ⟨a, live, ends⟩ := cyclic_relative_ends m gram one
    let _ := Schreier.graphLocallyFinite m a
    exact surfaceTypeAnnulus G m C hyp tf one (fun b bi three => someThree ⟨b, bi, three⟩)
      a live (WellNestedWordProblem.GraphEnds.finite_cut_of_nontrivial_end ends)

/-- A finitely generated group has a well-nested multiple-context-free
word problem exactly when it has a free subgroup of finite index. -/
theorem hasWellNestedWordProblem_iff_exists_finiteIndex_and_isFreeGroup {G : Type} [Group G] [Group.FG G] :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  refine ⟨fun wp => ?_, hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  obtain ⟨T, ev, ⟨mm⟩⟩ := WNPlane.fg_marking G
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  exact virtually_free_of_prime_torsion_separation_and_hierarchy m
    (prime_torsion_separation_of_well_nested_word_problem m wp) FiniteCyclicHierarchy.exists_of_fourPoint_of_torsionFree
    RelativeSurfaceMaps.Relative.nonempty_admissible_of_not_hasFreeSplitting rigid_hierarchy_obstruction_of_well_nested_word_problem wp

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.classification_of_boundary_no_global_cut_points
#print axioms WellNestedWordProblem.Classification.hasWellNestedWordProblem_iff_exists_finiteIndex_and_isFreeGroup
