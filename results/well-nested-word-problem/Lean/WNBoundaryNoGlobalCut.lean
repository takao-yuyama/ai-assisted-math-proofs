import WNBoundaryHeightSeparation
import WNBoundaryAnnularConnected
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- The no-global-cut-point implication for the ordinary based-ray
boundary of a one-ended infinite hyperbolic Cayley graph. -/
theorem locally_connected_of_uncut [Infinite G] (m:Marking ev) (C:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (ends:OneEnded ev)
    (uncut:∀p:Boundary (wordDistance m) (1:G),IsPreconnected ({p}ᶜ:Set (Boundary (wordDistance m) (1:G)))) :
    LocallyConnectedSpace (Boundary (wordDistance m) (1:G)) := by
  have unb := unbounded_of_infinite m
  apply locally_connected_of_detours m C (4*C) hyp unb
  by_contra fail
  obtain ⟨p,cut⟩ := global_cut_of_failed_detours m C hyp unb ends fail
  exact cut (uncut p)

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.locally_connected_of_uncut
