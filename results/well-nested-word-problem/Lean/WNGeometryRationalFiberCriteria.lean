import WNGeometryGlobalCutDescent
import WNGeometryFiberOneEnded
import WNGeometryFiberBaire
import WNGeometryFiberCompactSeparation

/-! The connected rational fibre obtained from a global cut gives a
proper one-ended subgroup as soon as its stabilizer is finitely generated.
The boundary finiteness and Baire conditions characterize this remaining
input for that very fibre. -/
namespace WellNestedWordProblem.Classification

open Set WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] [Infinite G] {ev : T → G}
variable (m : Marking ev)

theorem rational_fiber_descent_criteria (wp : IsWellNestedMCFL {w | read ev w = 1}) (ends : OneEnded ev)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (p : Boundary (wordDistance m) (1 : G))
    (cut : ¬ IsPreconnected ({p} : Set (Boundary (wordDistance m) (1 : G)))ᶜ) :
    ∃ (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C),
      letI := connected_boundary m C hyp ends
      letI := Electric.Combing.toGroup G
      ∃ z : RationalQuot (Boundary (wordDistance m) (1 : G)),
        let α := rationalAction (boundaryAction m C hyp)
        let F := rationalProjection ⁻¹' {z}
        let H := Geometry.RayBoundary.fiberStabilizer α z
        IsConnected F ∧ F.Nontrivial ∧ ¬ H.FiniteIndex ∧
          (H.FG ↔ ∀ n : ℕ, (Geometry.RayBoundary.separatedFiberOrbit m α rationalProjection z n).Finite) ∧
          (H.FG ↔ ¬ IsMeagre (Subtype.val ⁻¹' limitSet m H : Set F)) ∧
          (H.FG → (¬ ∃ L : Subgroup H, L.FiniteIndex ∧ IsFreeGroup L) ∧
            ∀ {U : Type} {gen : U → H}, Marking gen → OneEnded gen) := by
  obtain ⟨⟨C, hyp⟩, _⟩ := geometric_conclusions m wp
  let Y := Boundary (wordDistance m) (1 : G)
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let _ : CompactSpace Y := compact_boundary m C hyp
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let _ : T2Space (RationalQuot Y) := rational_quotient_hausdorff
  let noFree (group : Group G) : Prop :=
    letI := group
    ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H
  have agree : Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have bad' : noFree (Electric.Combing.toGroup G) := (congrArg noFree agree).mpr bad
  let _ : Nontrivial (RationalQuot Y) :=
    CutTree.rational_quotient_nontrivial_of_not_virtually_free m C hyp ends wp tf p cut bad'
  obtain ⟨z, connected, large⟩ := Geometry.RayBoundary.rational_quotient_has_large_fiber m C hyp
  let α := rationalAction (boundaryAction m C hyp)
  let q := @rationalProjection Y _ _
  have cont : Continuous q := continuous_quotient_mk'
  have equiv (g : G) (x : Y) : q (boundaryAction m C hyp g x) = α g (q x) := rfl
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨_, _, _, P, _, _, _, _, _, sound, big, law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  refine ⟨C, hyp, z, connected, large, ?_, ?_, ?_, ?_⟩
  · exact Geometry.RayBoundary.infinite_index_fiber m C hyp α q cont Quotient.mk_surjective equiv z large
  · exact Geometry.RayBoundary.fiber_fg_iff_finite_separated_orbits m C hyp α q equiv P sound big wp law cont z connected large
  · exact Geometry.RayBoundary.fiber_fg_iff_nonmeagre_limit m C hyp α q equiv P sound big wp law cont z connected large
  · intro fg
    exact ⟨Geometry.RayBoundary.fiber_not_free_of_fg m C hyp P sound big wp law α q cont equiv z connected large fg,
      fun {_ _} n => Geometry.RayBoundary.fiber_one_ended_of_fg m C hyp P sound big wp law α q cont equiv z connected large fg n⟩

#print axioms rational_fiber_descent_criteria

end WellNestedWordProblem.Classification
