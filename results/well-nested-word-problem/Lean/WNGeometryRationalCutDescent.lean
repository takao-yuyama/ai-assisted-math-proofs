import WNGeometryCutRecenterFibers
import WNGeometryFiberFreeObstruction
import WNGeometryInfiniteIndexFibers

/-! A nontrivial rational-cut quotient produces a proper infinite-index
nonelementary subgroup. Finite generation of its stabilizer suffices to
make it a smaller counterexample, without any finite-index
torsion-free assumption. -/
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

theorem rational_cut_subgroup [ConnectedSpace Y] [Nontrivial (RationalQuot Y)]
    (P:Presentation A) (sound:SoundReps A P) (big:Powers.BigPowers A.gen)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K):
    ∃z:RationalQuot Y,let H:=fiberStabilizer (rationalAction β) z
      ¬H.FiniteIndex ∧ ¬Group.IsVirtuallyCyclic H ∧
      (H.FG → ¬∃L:Subgroup H,L.FiniteIndex ∧ IsFreeGroup L) ∧
      closure (limitSet m H)=rationalProjection ⁻¹' {z}:=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : T2Space (RationalQuot Y):=rational_quotient_hausdorff
  let γ:=rationalAction β
  let π:=@rationalProjection Y _ _
  obtain ⟨z,con,non⟩:=rational_quotient_has_large_fiber m C hyp
  exact ⟨z,infinite_index_fiber m C hyp γ π continuous_quotient_mk' Quotient.mk_surjective (fun _ _=>rfl) z non,
    fiber_nonelementary m C hyp P sound big wp law γ π continuous_quotient_mk' (fun _ _=>rfl) z con non,
    fiber_not_free_of_fg m C hyp P sound big wp law γ π continuous_quotient_mk' (fun _ _=>rfl) z con non,
    connected_fiber_limit_closure m C hyp P sound big wp law γ π continuous_quotient_mk' (fun _ _=>rfl) z con non⟩

#print axioms rational_cut_subgroup
end WellNestedWordProblem.Geometry.RayBoundary
