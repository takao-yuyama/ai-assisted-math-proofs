import WNGeometryGlobalCutNonFinitelyGenerated
import WNGeometryElectricFiberFiniteness

/-! The bounded electric ball argument rules out the infinitely
generated rational fibre stabilizer forced by a global cut. -/
namespace WellNestedWordProblem.Classification

open Set WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] [Infinite G] {ev : T → G}

/-- The ordinary boundary is uncut in the one-ended, torsion-free
case needed at a rigid leaf of the cyclic hierarchy. -/
theorem no_global_cut_of_well_nested_word_problem
    (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1}) (ends : OneEnded ev)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (p : Boundary (wordDistance m) (1 : G)) : IsPreconnected ({p} : Set _)ᶜ := by
  by_contra cut
  obtain ⟨C, hyp, z, _, large, _, not_fg⟩ :=
    infinitely_generated_rational_stabilizer_of_global_cut m wp ends tf bad p cut
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨_, _, _, P, _, _, _, _, _, sound, big, law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  obtain ⟨⟨B, blocked⟩, embedded, _, _⟩ :=
    OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let Y := Boundary (wordDistance m) (1 : G)
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let _ : CompactSpace Y := compact_boundary m C hyp
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let _ : T2Space (RationalQuot Y) := rational_quotient_hausdorff
  let _ : Group G := Electric.Combing.toGroup G
  let α := rationalAction (boundaryAction m C hyp)
  let q := @rationalProjection Y _ _
  have cont : Continuous q := continuous_quotient_mk'
  have equiv (g : G) (x : Y) : q (boundaryAction m C hyp g x) = α g (q x) := rfl
  have connected (g : G) : IsPreconnected (q ⁻¹' {α g z}) := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (α g z)
    change q x = α g z at hx
    rw [← hx, Geometry.RayBoundary.rational_fiber]
    exact (rational_class_connected x).isPreconnected
  exact not_fg
    (Geometry.RayBoundary.fiber_fg_of_electric_bottleneck m C hyp P sound big embedded wp α q cont equiv B blocked large connected)

#print axioms no_global_cut_of_well_nested_word_problem

end WellNestedWordProblem.Classification
