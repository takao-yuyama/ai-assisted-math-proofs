import WNGeometryFiberFreeObstruction

/-! Every orbit of a nondegenerate connected fibre stabilizer
accumulates throughout that fibre. Restricted to the fibre its action
is minimal, even for infinitely generated stabilizers. -/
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

theorem fiber_in_every_orbit_closure {Z:Type} [TopologicalSpace Z] [T1Space Z]
    (P:Presentation A) (sound:SoundReps A P) (big:Powers.BigPowers A.gen)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (equiv:∀g x,q (β g x)=α g (q x)) (z:Z)
    (connected:IsConnected (q ⁻¹' {z})) (large:(q ⁻¹' {z}).Nontrivial) (x:Y):
    q ⁻¹' {z}⊆closure {u:Y | ∃g∈fiberStabilizer α z,u=β g x}:=by
  classical
  let H:=fiberStabilizer α z
  obtain ⟨d,hd,moved⟩:∃d∈H,β d x≠x:=by
    by_contra! fixes
    exact fiber_nonelementary m C hyp P sound big wp law α q cont equiv z connected large
      (point_stabilizer_elementary m C hyp wp H x fixes)
  let S:={u:Y | ∃g∈H,u=β g x}
  rw [←connected_fiber_limit_closure m C hyp P sound big wp law α q cont equiv z connected large]
  apply closure_minimal _ isClosed_closure
  apply (limit_subset_two_orbits m C hyp H moved).trans
  apply closure_mono
  rintro u ⟨g,hg,eq|eq⟩
  · exact ⟨g*d,H.mul_mem hg hd,by rw [map_mul,Homeomorph.mul_apply];exact eq⟩
  · exact ⟨g,hg,eq⟩

#print axioms fiber_in_every_orbit_closure
end WellNestedWordProblem.Geometry.RayBoundary
