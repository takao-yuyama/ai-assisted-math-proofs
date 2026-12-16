import WNGeometryConnectedBoundaryEnds
import WNGeometryIntrinsicLimitCriterion
import WNGeometryFiberLimitSets

/-! A finitely generated connected-fibre stabilizer is itself
one-ended. Its intrinsic boundary is the whole fibre. -/
namespace WellNestedWordProblem.Classification

open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary Set
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G}
variable (m : Marking ev)

theorem subgroup_one_ended_of_connected_limit
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (H : Subgroup G) (fg : H.FG) (connected : IsConnected (boundaryLimitOfSet m (H : Set G)))
    {U : Type} {gen : U → H} (n : Marking gen) : OneEnded gen := by
  obtain ⟨e⟩ := subgroup_limit_homeomorph m H n wp
  have conn : ConnectedSpace (Boundary (wordDistance n) (1 : H)) :=
    e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp connected)
  have parent : HasWellNestedWordProblem G := (hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mpr wp
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr fg
  have child : HasWellNestedWordProblem H := word_problem_of_embedding parent H.subtype H.subtype_injective
  have lang := (hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric n)).mp child
  obtain ⟨⟨C,hyp⟩,_⟩ := geometric_conclusions n lang
  exact one_ended_of_connected_boundary n C hyp conn

#print axioms subgroup_one_ended_of_connected_limit

end WellNestedWordProblem.Classification

namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance

variable {G T J I Z : Type} [GroupLaw G] [TopologicalSpace Z] [T1Space Z]
variable {ev : T → G} {A : Axes G J I}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)

theorem fiber_one_ended_of_fg
    (P : Presentation A) (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    {a b k K : ℕ} (law : MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α : G →* Z ≃ₜ Z) (q : Y → Z) (continuous : Continuous q)
    (equivariant : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))
    (z : Z) (connected : IsConnected (q ⁻¹' {z})) (large : (q ⁻¹' {z}).Nontrivial)
    (fg : (fiberStabilizer α z).FG)
    {U : Type} {gen : U → fiberStabilizer α z} (n : Marking gen) : OneEnded gen := by
  have lim := connected_fiber_limit_of_fg m C hyp P sound big wp law α q continuous equivariant z connected large fg
  apply WellNestedWordProblem.Classification.subgroup_one_ended_of_connected_limit m wp (fiberStabilizer α z) fg _ n
  change IsConnected (limitSet m (fiberStabilizer α z))
  rwa [lim]

#print axioms fiber_one_ended_of_fg

end WellNestedWordProblem.Geometry.RayBoundary
