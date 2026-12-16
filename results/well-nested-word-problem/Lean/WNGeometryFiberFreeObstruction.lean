import WNGeometryConnectedLimitObstruction
import WNGeometryComponentGenerators
import WNPlaneAbelian

/-! The stabilizer of a nondegenerate connected fibre is nonelementary.
When finitely generated it is itself a group with a well-nested word
problem that does not contain a free subgroup of finite index. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem fiber_not_free_of_fg {Z:Type} [TopologicalSpace Z] [T1Space Z]
    (P:Presentation A) (sound:SoundReps A P) (big:Powers.BigPowers A.gen)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (equiv:∀g x,q (β g x)=α g (q x)) (z:Z)
    (connected:IsConnected (q ⁻¹' {z})) (large:(q ⁻¹' {z}).Nontrivial) (fg:(fiberStabilizer α z).FG):
    ¬∃L:Subgroup (fiberStabilizer α z),L.FiniteIndex ∧ IsFreeGroup L:=by
  have lim:=connected_fiber_limit_of_fg m C hyp P sound big wp law α q cont equiv z connected large fg
  apply WellNestedWordProblem.Classification.connected_limit_obstructs_free m wp _ fg
  · change IsPreconnected (limitSet m (fiberStabilizer α z));rw [lim];exact connected.2
  · change (limitSet m (fiberStabilizer α z)).Nontrivial;rw [lim];exact large

theorem fiber_nonelementary {Z:Type} [TopologicalSpace Z] [T1Space Z]
    (P:Presentation A) (sound:SoundReps A P) (big:Powers.BigPowers A.gen)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (equiv:∀g x,q (β g x)=α g (q x)) (z:Z)
    (connected:IsConnected (q ⁻¹' {z})) (large:(q ⁻¹' {z}).Nontrivial):
    ¬Group.IsVirtuallyCyclic (fiberStabilizer α z):=by
  intro vc
  let H:=fiberStabilizer α z
  let _ : Group.IsVirtuallyCyclic H:=vc
  obtain ⟨L,cyc,fin⟩:=Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex H
  obtain ⟨v,rfl⟩:=L.isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have fg:H.FG:=TreeSplitting.fg_of_cyclic_index H v
  exact fiber_not_free_of_fg m C hyp P sound big wp law α q cont equiv z connected large fg
    ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup H).mp (WNPlane.virtually_free_of_vc H))

#print axioms fiber_not_free_of_fg
#print axioms fiber_nonelementary
end WellNestedWordProblem.Geometry.RayBoundary
