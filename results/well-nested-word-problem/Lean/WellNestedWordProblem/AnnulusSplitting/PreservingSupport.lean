import WellNestedWordProblem.AnnulusSplitting.PreservingFrontier
import WellNestedWordProblem.AnnulusSplitting.GeometricPatternCut
import WellNestedWordProblem.AnnulusSplitting.ClippedEdgeSupport
import WellNestedWordProblem.AnnulusSplitting.MinimalEmbeddedPattern

/-! The compact frontier descends to the cyclic cover. All crossing
edges of its vertex side are supported on the projected fragment. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingSupport {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
local notation "Cover" => CosetCover v (1 : G)

set_option maxHeartbeats 1450000 in
/-- The open periodic union is the full preimage of its image in the
cyclic cover. -/
theorem preimage_image_union_geometricDeckOrbit (g : G) (O : Set Cover) :
    let π := v.mapTotalSheet (identityCosetToCoset g)
    let W := ⋃ n, geometricDeckOrbit g O n
    π ⁻¹' (π '' W) = W := by
  let π := v.mapTotalSheet (identityCosetToCoset g)
  ext x
  constructor
  · rintro ⟨y, hit, same⟩
    obtain ⟨k, atX⟩ := (mapTotalSheet_identityCosetToCoset_equal_iff (v := v) g y x).mp same
    obtain ⟨n, on⟩ := mem_iUnion.mp hit
    exact mem_iUnion.mpr ⟨n + k, atX ▸ (geometricDeckOrbit_shift g O n k y).mpr on⟩
  · exact fun hx => mem_image_of_mem π hx

set_option maxHeartbeats 1650000 in
/-- The invariant open union descends to an open region. Its actual
frontier in the quotient is compact and equals the image of one
retained fragment. -/
theorem LocallyShortestAxis.preserving_frontier_descends {a : G}
    (A : LocallyShortestAxis v a) (g : G) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (finiteSides : LocallyFinite (A.geometricSideOrbit g i))
    (apart : ∀ j k, j + 1 < k → Disjoint (closure (A.geometricSideOrbit g i j))
      (closure (A.geometricSideOrbit g i k)))
    (compact : IsCompact (preservingShoreFragment (A.geometricSideOrbit g i) 0)) :
    let S := A.geometricSideOrbit g i
    let π := v.mapTotalSheet (identityCosetToCoset g)
    let U := π '' ⋃ n, S n
    IsOpen U ∧ IsCompact (_root_.frontier U) ∧ _root_.frontier U = π '' preservingShoreFragment S 0 := by
  let S := A.geometricSideOrbit g i
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let W : Set Cover := ⋃ n, S n
  let U := π '' W
  obtain ⟨continuousπ, openπ, onto⟩ := mapTotalSheet_identityCosetToCoset_properties (v := v) g
  have lift : π ⁻¹' U = W :=
    preimage_image_union_geometricDeckOrbit g (A.side i)
  have liftBoundary : π ⁻¹' _root_.frontier U = _root_.frontier W := by
    rw [openπ.preimage_frontier_eq_frontier_preimage continuousπ, lift]
  have imageBoundary : _root_.frontier U = π '' preservingShoreFragment S 0 := by
    rw [← Set.image_preimage_eq (_root_.frontier U) onto, liftBoundary]
    exact A.image_preserving_frontier_eq_initial_fragment g i dim finiteSides apart
  exact ⟨openπ _ (isOpen_iUnion (A.isOpen_geometricSideOrbit g i dim)),
    imageBoundary.symm ▸ compact.image continuousπ, imageBoundary⟩

set_option maxHeartbeats 1000000 in
/-- The realization of an edge across an open vertex shore meets the
frontier of the open set. -/
theorem edge_hits_frontier_of_crossing (g : G)
    {U : Set (CosetCover v g)} (openU : IsOpen U) {x y : V × Geometry.Schreier.Vertex g}
    (edge : (liftedGraph v g).Adj x y)
    (cross : ¬ ((fiberAtVertex v g x.1 x.2).val ∈ U ↔ (fiberAtVertex v g y.1 y.2).val ∈ U)) :
    ∃ t : unitInterval, liftedEdgePoint v g edge t ∈ _root_.frontier U := by
  let vertexPoint (z : V × Geometry.Schreier.Vertex g) := (fiberAtVertex v g z.1 z.2).val
  let w := liftedGraphEdgePath v g edge
  by_contra noHit
  have covers : range w ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨t, rfl⟩
    by_cases on : w t ∈ U
    · exact Or.inl on
    · exact Or.inr (fun close => noHit ⟨t, by
        change w t ∈ _root_.frontier U
        rw [_root_.frontier, openU.interior_eq]
        exact ⟨close, on⟩⟩)
  have separate : range w ∩ (U ∩ (closure U)ᶜ) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h.2.2 (subset_closure h.2.1))
  have inStart : vertexPoint x ∈ range w := ⟨0, w.source⟩
  have inFinish : vertexPoint y ∈ range w := ⟨1, w.target⟩
  rcases (isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_range w.continuous))
    U (closure U)ᶜ openU isClosed_closure.isOpen_compl covers separate with allL | allR
  · exact cross (iff_of_true (allL inStart) (allL inFinish))
  · exact cross (iff_of_false (fun h => allR inStart (subset_closure h))
      (fun h => allR inFinish (subset_closure h)))

set_option maxHeartbeats 1450000 in
/-- A compact frontier in the cyclic cover meets every graph edge
crossing its open region, and only finitely many vertices are incident
to crossing edges. -/
theorem finite_vertex_frontier_of_compact_coset_frontier (g : G)
    (U : Set (CosetCover v g)) (openU : IsOpen U) (compact : IsCompact (_root_.frontier U)) :
    let vertexPoint (x : V × Geometry.Schreier.Vertex g) := (fiberAtVertex v g x.1 x.2).val
    let W := vertexPoint ⁻¹' U
    (WellNestedWordProblem.GraphEnds.frontier (liftedGraph v g) W).Finite ∧
      ∀ {x y : V × Geometry.Schreier.Vertex g} (edge : (liftedGraph v g).Adj x y), ¬ (x ∈ W ↔ y ∈ W) →
        ∃ t : unitInterval, liftedEdgePoint v g edge t ∈ _root_.frontier U := by
  let D := liftedGraph v g
  let vertexPoint (x : V × Geometry.Schreier.Vertex g) := (fiberAtVertex v g x.1 x.2).val
  let W := vertexPoint ⁻¹' U
  let _ := graphLocallyFinite v g
  obtain ⟨F, starCover⟩ := finite_active_vertices v g compact
  refine ⟨((touchingEdges_finite D F.finite_toSet).image Prod.fst).subset ?_, fun {_ _} e h => edge_hits_frontier_of_crossing g openU e h⟩
  rintro x ⟨y, edge, cross⟩
  obtain ⟨t, hit⟩ := edge_hits_frontier_of_crossing g openU edge cross
  obtain ⟨u, member, active⟩ := starCover _ hit
  have endpoint : u = x ∨ u = y :=
    CutChart.hasVertex_of_active (c := CutChart.edge edge) (t := t) active
  have endpointIn : x ∈ F ∨ y ∈ F := by
    rcases endpoint with rfl | rfl
    · exact Or.inl member
    · exact Or.inr member
  exact ⟨(x, y), ⟨edge, endpointIn⟩, rfl⟩


set_option maxHeartbeats 3000000 in
/-- Every crossing edge of the descended vertex side is the projection
of a marker retained in the reference fragment. This bounds the weight
of the candidate cut by the number of retained markers. -/
theorem LocallyShortestAxis.preserving_vertexSide_marker_bound {a : G}
    (A : LocallyShortestAxis v a) (g : G) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (finiteSides : LocallyFinite (A.geometricSideOrbit g i))
    (apart : ∀ j k, j + 1 < k → Disjoint (closure (A.geometricSideOrbit g i j))
      (closure (A.geometricSideOrbit g i k)))
    (compact : IsCompact (preservingShoreFragment (A.geometricSideOrbit g i) 0)) :
    let S := A.geometricSideOrbit g i
    let π := v.mapTotalSheet (identityCosetToCoset g)
    let U := π '' ⋃ n, S n
    let W := (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹' U
    let marks := {e : RegularCutEdge v a A.shore | cutEdgePoint A.positions e ∈ preservingShoreFragment S 0}
    let project (e : RegularCutEdge v a A.shore) :=
      (cutEdgeCell v 1 (regularCutSide v a A.shore) e).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
    (WellNestedWordProblem.GraphEnds.frontier (liftedGraph v g) W).Finite ∧
      range (cutNormalType v g W).edge ⊆ project '' marks ∧
      (crossingEdges (liftedGraph v g) W).ncard ≤ marks.ncard := by
  let S := A.geometricSideOrbit g i
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let U := π '' ⋃ n, S n
  let W := (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹' U
  let fragment := preservingShoreFragment S 0
  let marks := {e : RegularCutEdge v a A.shore | cutEdgePoint A.positions e ∈ fragment}
  let project (e : RegularCutEdge v a A.shore) :=
    (cutEdgeCell v 1 (regularCutSide v a A.shore) e).mapSheet
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
  obtain ⟨openU, small, frontierEq⟩ := A.preserving_frontier_descends g i dim finiteSides apart compact
  obtain ⟨finiteFrontier, hits⟩ := finite_vertex_frontier_of_compact_coset_frontier (v := v) g U openU small
  have supported : range (cutNormalType v g W).edge ⊆ project '' marks := by
    rintro _ ⟨e, rfl⟩
    obtain ⟨t, hit⟩ := hits e.property.1 (fun same => e.property.2.2 (same.mp e.property.2.1))
    rw [frontierEq] at hit
    obtain ⟨z, onFragment, projected⟩ := hit
    have onTrace := onFragment.1
    change z ∈ closure (A.geometricSideOrbit g i 0) \ A.geometricSideOrbit g i 0 at onTrace
    rw [A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim i] at onTrace
    have inEdge : π z ∈ range ((cutEdgeCell v g W e).realization (by decide)) := by
      change π z = liftedEdgePoint v g e.property.1 t at projected
      rw [projected]
      exact ⟨graphEdgeParameter v g e.property.1 t, liftedEdgePoint_eq_realization v g e.property.1 t⟩
    obtain ⟨d, point, cell⟩ := exists_cutEdgePoint_of_projected_trace_in_edge A.positions
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g) onTrace inEdge
    exact ⟨d, by change cutEdgePoint A.positions d ∈ fragment; rwa [point], cell⟩
  have finite : marks.Finite := finite_cutEdges_with_point_in_compact A.positions compact
  refine ⟨finiteFrontier, supported, ?_⟩
  calc
    (crossingEdges (liftedGraph v g) W).ncard = (range (cutNormalType v g W).edge).ncard := by
      exact (Set.ncard_range_of_injective (cutEdgeCell_injective (v := v) (a := g) W)).symm
    _ ≤ (project '' marks).ncard := Set.ncard_le_ncard supported (finite.image project)
    _ ≤ marks.ncard := Set.ncard_image_le finite

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.preserving_frontier_descends
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.finite_vertex_frontier_of_compact_coset_frontier
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.preserving_vertexSide_marker_bound
