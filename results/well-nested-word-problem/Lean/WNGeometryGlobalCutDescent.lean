import WNGeometryCutComponentAction
import WNGeometryRationalCutDescent
import WNGrammarHyperbolicity

/-! A global cut in a one-ended torsion-free counterexample leads to
a proper nonelementary rational-fibre stabilizer. -/
namespace WellNestedWordProblem.Classification

open Set WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] [Infinite G] {ev : T → G}
variable (m : Marking ev)

theorem rational_fiber_of_global_cut (wp : IsWellNestedMCFL {w | read ev w = 1}) (ends : OneEnded ev)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (p : Boundary (wordDistance m) (1 : G))
    (cut : ¬ IsPreconnected ({p} : Set (Boundary (wordDistance m) (1 : G)))ᶜ) :
    ∃ (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C),
      letI := connected_boundary m C hyp ends
      letI := Electric.Combing.toGroup G
      ∃ z : RationalQuot (Boundary (wordDistance m) (1 : G)),
        let H := Geometry.RayBoundary.fiberStabilizer (rationalAction (boundaryAction m C hyp)) z
        ¬ H.FiniteIndex ∧ ¬ Group.IsVirtuallyCyclic H ∧
          (H.FG → ¬ ∃ L : Subgroup H, L.FiniteIndex ∧ IsFreeGroup L) ∧
          closure (limitSet m H) = rationalProjection ⁻¹' {z} := by
  obtain ⟨⟨C, hyp⟩, _⟩ := geometric_conclusions m wp
  let _ : ConnectedSpace (Boundary (wordDistance m) (1 : G)) := connected_boundary m C hyp ends
  let noFree (group : Group G) : Prop :=
    letI := group
    ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H
  have agree : Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have bad' : noFree (Electric.Combing.toGroup G) := (congrArg noFree agree).mpr bad
  let _ : Nontrivial (RationalQuot (Boundary (wordDistance m) (1 : G))) :=
    CutTree.rational_quotient_nontrivial_of_not_virtually_free m C hyp ends wp tf p cut bad'
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨_, _, _, P, _, _, _, _, _, sound, big, law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  exact ⟨C, hyp, rational_cut_subgroup m C hyp P sound big wp law⟩

#print axioms rational_fiber_of_global_cut

end WellNestedWordProblem.Classification
