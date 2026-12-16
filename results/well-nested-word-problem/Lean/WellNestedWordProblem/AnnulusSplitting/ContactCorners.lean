import WellNestedWordProblem.AnnulusSplitting.ContactBranch
import WellNestedWordProblem.AnnulusSplitting.CornerCompactness

/-! A departure at a common positioned edge gives four nonempty
geometric corners for locally shortest cuts. Reversing the first cut
handles the case of opposed orientations without changing either trace. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusContactCorners {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (p : CutEdge v 1 A → EdgePosition) (q : CutEdge v 1 B → EdgePosition)

local notation "P" => projectivePositions (fun e => cutCoordinate v 1 e (p e))
local notation "Q" => projectivePositions (fun e => cutCoordinate v 1 e (q e))
local notation "TA" => cutNormalType v 1 A
local notation "TB" => cutNormalType v 1 B
local notation "X" => cutGeodesicTrace v 1 p

private theorem realizedVertex_eq_of_coincide {eA : CutEdge v 1 A} {eB : CutEdge v 1 B}
    (agrees : cutEdgesCoincide v 1 p q eA eB) : (TA).realizeVertex P eA = (TB).realizeVertex Q eB := by
  rw [geodesicVertex_eq_liftedEdgePoint v p eA, geodesicVertex_eq_liftedEdgePoint v q eB, ← agrees.2]
  exact liftedEdgePoint_congr v 1 eA.property.1 eB.property.1 agrees.1 _

private theorem directed_coincidence_of_realizedVertex_mem_trace {eA : CutEdge v 1 A} {eB : CutEdge v 1 B}
    (same : eA.val = eB.val) (hit : (TB).realizeVertex Q eB ∈ X) : cutEdgesCoincide v 1 p q eA eB := by
  rw [geodesicVertex_eq_liftedEdgePoint v q eB, ← liftedEdgePoint_congr v 1 eA.property.1 eB.property.1 same,
    liftedEdgePoint_mem_cutGeodesicTrace_iff v 1 p eA] at hit
  exact ⟨same, Subtype.ext (sideParameter_strictMonoOn.injOn (p eA).property (q eB).property hit.symm)⟩

private theorem LocallyShortestRegularCut.nonempty_corners_of_directed_departure
    (minA : LocallyShortestRegularCut v A p) (minB : LocallyShortestRegularCut v B q)
    {eA : CutEdge v 1 A} {g : CutGerm v 1 B} (agrees : cutEdgesCoincide v 1 p q eA g.vertex)
    (departs : ¬ range ((TB).realizeArc Q g) ⊆ X) :
    ∀ i j : Bool, (cutGeodesicSide v 1 p i ∩ cutGeodesicSide v 1 q j).Nonempty := by
  have inc : (cutEdgeCell v 1 A eA).Incidence g.face := cutEdgeCell_congr v 1 eA g.vertex agrees.1 ▸ g.property
  apply LocallyShortestRegularCut.nonempty_geodesic_corners_at_directed_contact v p q minA minB agrees inc
  rintro ⟨dA, dB, _, incB, _, distinctB, partner⟩
  let h := (TB).other g
  have hNe : h.vertex ≠ g.vertex := fun eq => (TB).other_edge g (congrArg (cutEdgeCell v 1 B) eq)
  have other : dB = h.vertex := cutEdge_unique_other v 1 B g.property incB ((TB).other_incidence g) distinctB hNe
  let arc := (TB).realizeArc Q g
  have firstIn : arc 0 ∈ X := by
    rw [arc.source, ← realizedVertex_eq_of_coincide v p q agrees]
    exact realizeVertex_mem_cutGeodesicTrace v 1 p eA
  have lastIn : arc 1 ∈ X := by
    rw [arc.target, ← other, ← realizedVertex_eq_of_coincide v p q partner]
    exact realizeVertex_mem_cutGeodesicTrace v 1 p dA
  have different : arc 0 ≠ arc 1 := fun eq => by
    have same := congrArg (fun t : unitInterval => (t : ℝ)) ((TB).realizeArc_injective Q g eq)
    norm_num at same
  have included := trace_subset_on_face_of_two_common_points v 1 p q g.face
    ⟨⟨firstIn, realizeArc_mem_cutGeodesicTrace v 1 q g 0⟩, (TB).realizeArc_mem_realization Q g rfl 0⟩
    ⟨⟨lastIn, realizeArc_mem_cutGeodesicTrace v 1 q g 1⟩, (TB).realizeArc_mem_realization Q g rfl 1⟩ different
  apply departs
  rintro _ ⟨t, rfl⟩
  exact included ⟨realizeArc_mem_cutGeodesicTrace v 1 q g t, (TB).realizeArc_mem_realization Q g rfl t⟩

/-- A shared positioned endpoint with an arc of the second cut leaving
the first supplies a point in each of the four geometric corners. -/
theorem LocallyShortestRegularCut.nonempty_geodesic_corners_of_departing_arc
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A p) (minB : LocallyShortestRegularCut v B q)
    {eA : CutEdge v 1 A} {g : CutGerm v 1 B}
    (same : (TA).realizeVertex P eA = (TB).realizeVertex Q g.vertex)
    (departs : ¬ range ((TB).realizeArc Q g) ⊆ X) :
    ∀ i j : Bool, (cutGeodesicSide v 1 p i ∩ cutGeodesicSide v 1 q j).Nonempty := by
  let eB := g.vertex
  have hit : (TB).realizeVertex Q eB ∈ X := same ▸ realizeVertex_mem_cutGeodesicTrace v 1 p eA
  obtain ⟨leftA, rightA⟩ := cutEdgeEnds v 1 A eA
  obtain ⟨leftB, rightB⟩ := cutEdgeEnds v 1 B eB
  have atLeft : (cutEdgeCell v 1 B eB).HasVertex eA.val.1 :=
    hasVertex_of_active_in_chart v 1 (by decide) (same ▸ realizedVertex_active v 1 p leftA)
  have atRight : (cutEdgeCell v 1 B eB).HasVertex eA.val.2 :=
    hasVertex_of_active_in_chart v 1 (by decide) (same ▸ realizedVertex_active v 1 p rightA)
  rcases LiftedCell.eq_end_of_hasVertex leftB rightB atLeft eB.property.1.1.ne with x | x <;>
    rcases LiftedCell.eq_end_of_hasVertex leftB rightB atRight eB.property.1.1.ne with y | y
  · exact (eA.property.1.ne (x.trans y.symm)).elim
  · exact LocallyShortestRegularCut.nonempty_corners_of_directed_departure v p q minA minB
      (directed_coincidence_of_realizedVertex_mem_trace v p q (Prod.ext x y) hit) departs
  · let rev (e : CutEdge v 1 Aᶜ) := DirectedSide.reversePosition (p (flipCutEdge v 1 A e))
    let e' := (flipCutEdge v 1 A).symm eA
    have revEdge : e'.val = eB.val := Prod.ext y x
    have revTrace : cutGeodesicTrace v 1 rev = X := cutGeodesicTrace_complement v 1 p
    have revAgrees := directed_coincidence_of_realizedVertex_mem_trace v rev q revEdge (revTrace.symm ▸ hit)
    have corners := LocallyShortestRegularCut.nonempty_corners_of_directed_departure v rev q
      minA.complement minB revAgrees (by rwa [revTrace])
    intro i j
    obtain ⟨z, hRev, hB⟩ := corners (!i) j
    have outside : z ∈ Xᶜ := revTrace ▸ cutGeodesicSide_subset_compl v 1 rev (!i) hRev
    rw [compl_cutGeodesicTrace_eq_sides v 1 p dim] at outside
    have hA : z ∈ cutGeodesicSide v 1 p i := by
      cases i
      · exact outside.resolve_left (fun bad => Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 rev)
          hRev (cutGeodesicSide_subset_reverse v 1 p dim true bad))
      · exact outside.resolve_right (fun bad => Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 rev)
          (cutGeodesicSide_subset_reverse v 1 p dim false bad) hRev)
    exact ⟨z, hA, hB⟩
  · exact (eA.property.1.ne (x.trans y.symm)).elim

variable (a b : G) {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}

/-- Intersecting independent-period locally shortest axes in a one-ended
regular cover have both noncompact tails on different sides of the
other axis, including when their only intersections are contacts. -/
theorem exists_regular_trace_tails_on_opposite_sides_of_intersection
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (liftedGraph v (1 : G)).Preconnected) (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (liveA : Function.Injective (fun n : ℤ => a ^ n))
    (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)
    (joinA : (regularMidpointGraph v a S).Preconnected) (joinB : (regularMidpointGraph v b U).Preconnected)
    (minA : LocallyShortestRegularCut v (regularCutSide v a S) p)
    (minB : LocallyShortestRegularCut v (regularCutSide v b U) q)
    (meet : (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q).Nonempty) :
    let W := cutGeodesicTrace v 1 p \ cutGeodesicTrace v 1 q
    ∃ xp ∈ W, ∃ xm ∈ W, ∃ bp bm : Bool,
      bp ≠ bm ∧ connectedComponentIn W xp ⊆ cutGeodesicSide v 1 q bp ∧
      connectedComponentIn W xm ⊆ cutGeodesicSide v 1 q bm ∧
      ¬ IsCompact (closure (connectedComponentIn W xp)) ∧
      ¬ IsCompact (closure (connectedComponentIn W xm)) ∧
      ∀ z, ¬ IsCompact (closure (connectedComponentIn W z)) →
        connectedComponentIn W z = connectedComponentIn W xp ∨ connectedComponentIn W z = connectedComponentIn W xm := by
  classical
  by_cases transverse : ∃ f : CoverCell v (1 : G) 3, cutFaceChordsCross v 1 p q f
  · obtain ⟨f, cross⟩ := transverse
    exact exists_regular_trace_tails_on_opposite_sides_of_transverse_crossing v a b p q ambient oneEnd
      dim liveA liveB trivial cutA cutB joinA joinB e d minA minB cross
  have noTransverse : ∀ f, ¬ cutFaceChordsCross v 1 p q f := fun f cross => transverse ⟨f, cross⟩
  obtain ⟨eA, eB, endpoint, g, begins, departs⟩ :=
    exists_regular_shared_endpoint_with_departing_arc_of_no_transverse_crossing v a b
      dim liveB trivial cutA cutB joinB d p q meet noTransverse
  have nonempty := LocallyShortestRegularCut.nonempty_geodesic_corners_of_departing_arc v p q dim minA minB
    (eA := eA) (g := g) (by rwa [begins]) departs
  have corners := infinite_regularCutCorners_of_nonempty_geodesic_corners v a b dim liveA trivial
    cutA cutB e d p q joinA joinB minA minB meet nonempty
  exact exists_regular_trace_tails_on_opposite_sides_of_infinite_corners v a b p q ambient oneEnd
    dim liveA liveB cutA cutB joinA joinB e d (isCompact_regularCutGeodesicTraces_inter v a b trivial cutA cutB p q)
    corners

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.nonempty_geodesic_corners_of_departing_arc
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_trace_tails_on_opposite_sides_of_intersection
