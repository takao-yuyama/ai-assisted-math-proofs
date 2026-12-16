import WNGeometryRationalFiberCriteria
import WNGeometryRationalFiberNoCompactDomain

/-! In the global-cut branch, the nondegenerate rational fibre has
a proper stabilizer which cannot be finitely generated. -/
namespace WellNestedWordProblem.Classification

open Set WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] [Infinite G] {ev : T → G}
variable (m : Marking ev)

theorem infinitely_generated_rational_stabilizer_of_global_cut
    (wp : IsWellNestedMCFL {w | read ev w = 1}) (ends : OneEnded ev)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (p : Boundary (wordDistance m) (1 : G))
    (cut : ¬ IsPreconnected ({p} : Set (Boundary (wordDistance m) (1 : G)))ᶜ) :
    ∃ (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C),
      letI := connected_boundary m C hyp ends
      letI := Electric.Combing.toGroup G
      ∃ z : RationalQuot (Boundary (wordDistance m) (1 : G)),
        let H := Geometry.RayBoundary.fiberStabilizer (rationalAction (boundaryAction m C hyp)) z
        IsConnected (rationalProjection ⁻¹' {z}) ∧ (rationalProjection ⁻¹' {z}).Nontrivial ∧
          ¬ H.FiniteIndex ∧ ¬ H.FG := by
  obtain ⟨C,hyp,z,connected,large,index,_⟩ := rational_fiber_descent_criteria m wp ends tf bad p cut
  let Y := Boundary (wordDistance m) (1 : G)
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨_, _, _, P, _, _, _, _, _, sound, big, law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  let _ : Group G := Electric.Combing.toGroup G
  let α := rationalAction (boundaryAction m C hyp)
  let H := Geometry.RayBoundary.fiberStabilizer α z
  let _ : Nontrivial (RationalQuot Y) := by
    rcases subsingleton_or_nontrivial (RationalQuot Y) with only | many
    · let _ : Subsingleton (RationalQuot Y) := only
      have top : H = ⊤ :=
        top_unique (fun g _ => (show α g z = z from Subsingleton.elim _ _))
      have finite : H.FiniteIndex := by rw [top]; infer_instance
      exact False.elim (index finite)
    · exact many
  exact ⟨C,hyp,z,connected,large,index,
    Geometry.RayBoundary.rational_fiber_not_fg_of_nontrivial_quotient m C hyp P sound big wp law z connected large⟩

#print axioms infinitely_generated_rational_stabilizer_of_global_cut

end WellNestedWordProblem.Classification
