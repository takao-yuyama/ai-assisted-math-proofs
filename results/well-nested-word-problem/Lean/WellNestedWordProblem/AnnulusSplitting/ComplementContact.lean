import WellNestedWordProblem.AnnulusSplitting.ComplementBoundary
import WellNestedWordProblem.AnnulusSplitting.ContactOrder
import WellNestedWordProblem.AnnulusSplitting.GeodesicFrontier
import WellNestedWordProblem.AnnulusSplitting.VertexLinks

/-! A compact complementary component would approach a shared placed
vertex. At that edge the cuts either point in opposite directions,
contradicting weight minimality, or point in the same direction,
contradicting the first-variation comparison. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusComplementContact {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G)

/-- The positioned vertex of a geodesic cut is the corresponding point
of its oriented lifted edge. -/
theorem geodesicVertex_eq_liftedEdgePoint {a : G} {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) :
    let t := sideParameter (p e).val
    let ht := sideParameter_mem (p e).property
    (cutNormalType v a S).realizeVertex (projectivePositions (fun i => cutCoordinate v a i (p i))) e =
      liftedEdgePoint v a e.property.1 ⟨t,ht.1.le,ht.2.le⟩ := by
  classical
  have coords : projectivePositions (fun i => cutCoordinate v a i (p i)) =
      fun i => cutCoordinate v a i (projectivePositions p i) := by
    funext d
    by_cases ordered : (edgeFirst (cutEdgeCell v a S d).base).val = d.val.1.1
    · simp only [projectivePositions,cutCoordinate,ite_eq_left ordered]
    · simp only [projectivePositions,cutCoordinate,ite_eq_right ordered]
      exact Subtype.ext (sideParameter_mirror (p d).val)
  dsimp only
  rw [coords]
  exact cutVertex_eq_liftedEdgePoint v a e (projectivePositions p e)

variable {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (p : CutEdge v 1 A → EdgePosition) (q : CutEdge v 1 B → EdgePosition)

local notation "X" => cutGeodesicTrace v 1 p
local notation "Y" => cutGeodesicTrace v 1 q
local notation "Ω" => (X ∪ Y)ᶜ

private theorem LocallyShortestRegularCut.no_compact_complement_component_in_difference_corner
    [PreconnectedSpace (CosetCover v (1 : G))] (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A p) (minB : LocallyShortestRegularCut v B q)
    (connectedA : IsPreconnected X) (connectedB : IsPreconnected Y) (meet : (X ∩ Y).Nonempty)
    (noncompactA : ¬ IsCompact X) {x : CosetCover v (1 : G)} (hx : x ∈ Ω)
    (sideA : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 p true)
    (sideB : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 q false) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  intro compact
  obtain ⟨z,near,eA,eB,leftAt,rightAt,_⟩ :=
    LocallyShortestRegularCut.compact_closure_component_meets_shared_endpoint_without_local_containment
      v p q dim minA minB connectedA connectedB meet noncompactA hx compact
  obtain ⟨leftA,rightA⟩ := cutEdgeEnds v 1 A eA
  have activeLeft : activeVertex v 1 z eA.val.1 := leftAt ▸ realizedVertex_active v 1 p leftA
  have activeRight : activeVertex v 1 z eA.val.2 := leftAt ▸ realizedVertex_active v 1 p rightA
  obtain ⟨leftB,rightB⟩ := cutEdgeEnds v 1 B eB
  have atBLeft : (cutEdgeCell v 1 B eB).HasVertex eA.val.1 :=
    hasVertex_of_active_in_chart v 1 (by decide) (rightAt.symm ▸ activeLeft)
  have atBRight : (cutEdgeCell v 1 B eB).HasVertex eA.val.2 :=
    hasVertex_of_active_in_chart v 1 (by decide) (rightAt.symm ▸ activeRight)
  have first := LiftedCell.eq_end_of_hasVertex leftB rightB atBLeft eB.property.1.1.ne
  have last := LiftedCell.eq_end_of_hasVertex leftB rightB atBRight eB.property.1.1.ne
  rcases first with i | i <;> rcases last with j | j
  · exact eA.property.1.ne (i.trans j.symm)
  · have directed : eA.val = eB.val := Prod.ext i j
    let t := sideParameter (p eA).val
    let ht := sideParameter_mem (p eA).property
    let u : unitInterval := ⟨t,ht.1.le,ht.2.le⟩
    have isA : liftedEdgePoint v 1 eA.property.1 u = z :=
      (geodesicVertex_eq_liftedEdgePoint v p eA).symm.trans leftAt
    have isB : liftedEdgePoint v 1 eB.property.1 u = z :=
      (liftedEdgePoint_congr v 1 eA.property.1 eB.property.1 directed u).symm.trans isA
    have inY : liftedEdgePoint v 1 eB.property.1 u ∈ Y := by
      rw [isB,cutGeodesicTrace_eq_projective_trace]
      exact Or.inl ⟨eB,rightAt⟩
    have equal := (liftedEdgePoint_mem_cutGeodesicTrace_iff v 1 q eB u).mp inY
    have same : p eA = q eB :=
      Subtype.ext (sideParameter_strictMonoOn.injOn (p eA).property (q eB).property equal)
    exact LocallyShortestRegularCut.no_compact_closure_at_active_shared_directed_edge
      v p q dim minA minB ⟨directed,same⟩ sideA sideB activeLeft activeRight near compact
  · have inside : eA.val.1 ∈ A \ B := ⟨eA.property.2.1,i.symm ▸ eB.property.2.2⟩
    have outside : eA.val.2 ∈ B \ A := ⟨j.symm ▸ eB.property.2.1,eA.property.2.2⟩
    exact LocallyShortestRegularCut.no_compact_closure_at_active_opposed_edge
      v p q dim minA minB inside outside eA.property.1 sideA sideB activeLeft near compact
  · exact eA.property.1.ne (i.trans j.symm)

/-- Intersecting, connected, locally shortest traces in a connected cover
have no complementary component with compact closure if the first trace
is noncompact. Shared arcs and edge contacts are allowed. -/
theorem LocallyShortestRegularCut.no_compact_complement_component
    [PreconnectedSpace (CosetCover v (1 : G))] (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A p) (minB : LocallyShortestRegularCut v B q)
    (connectedA : IsPreconnected X) (connectedB : IsPreconnected Y) (meet : (X ∩ Y).Nonempty)
    (noncompactA : ¬ IsCompact X) {x : CosetCover v (1 : G)} (hx : x ∈ Ω) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  have outsideA : connectedComponentIn Ω x ⊆ Xᶜ := fun _ h trace =>
    connectedComponentIn_subset Ω x h (Or.inl trace)
  have outsideB : connectedComponentIn Ω x ⊆ Yᶜ := fun _ h trace =>
    connectedComponentIn_subset Ω x h (Or.inr trace)
  obtain ⟨sideA,hasA⟩ := exists_cutGeodesicSide_of_preconnected v 1 p dim
    isPreconnected_connectedComponentIn outsideA
  obtain ⟨sideB,hasB⟩ := exists_cutGeodesicSide_of_preconnected v 1 q dim
    isPreconnected_connectedComponentIn outsideB
  let revA := fun e => DirectedSide.reversePosition (p (flipCutEdge v 1 A e))
  let revB := fun e => DirectedSide.reversePosition (q (flipCutEdge v 1 B e))
  have traceA : cutGeodesicTrace v 1 revA = X := cutGeodesicTrace_complement v 1 p
  have traceB : cutGeodesicTrace v 1 revB = Y := cutGeodesicTrace_complement v 1 q
  cases sideA <;> cases sideB
  · have onLeft : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 revA true :=
      fun _ h => cutGeodesicSide_subset_reverse v 1 p dim false (hasA h)
    have result := LocallyShortestRegularCut.no_compact_complement_component_in_difference_corner v revA q dim
      minA.complement minB (by rwa [traceA]) connectedB (by rwa [traceA]) (by rwa [traceA])
      (by simpa only [traceA] using hx) (by simpa only [traceA] using onLeft) (by simpa only [traceA] using hasB)
    simpa only [traceA] using result
  · have onLeft : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 revA true :=
      fun _ h => cutGeodesicSide_subset_reverse v 1 p dim false (hasA h)
    have onRight : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 revB false :=
      fun _ h => cutGeodesicSide_subset_reverse v 1 q dim true (hasB h)
    have result := LocallyShortestRegularCut.no_compact_complement_component_in_difference_corner
      v revA revB dim minA.complement minB.complement (by rwa [traceA]) (by rwa [traceB])
      (by rwa [traceA,traceB]) (by rwa [traceA]) (by simpa only [traceA,traceB] using hx)
      (by simpa only [traceA,traceB] using onLeft) (by simpa only [traceA,traceB] using onRight)
    simpa only [traceA,traceB] using result
  · exact LocallyShortestRegularCut.no_compact_complement_component_in_difference_corner v p q dim
      minA minB connectedA connectedB meet noncompactA hx hasA hasB
  · have onRight : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 revB false :=
      fun _ h => cutGeodesicSide_subset_reverse v 1 q dim true (hasB h)
    have result := LocallyShortestRegularCut.no_compact_complement_component_in_difference_corner v p revB dim
      minA minB.complement connectedA (by rwa [traceB]) (by rwa [traceB]) noncompactA
      (by simpa only [traceB] using hx) (by simpa only [traceB] using hasA) (by simpa only [traceB] using onRight)
    simpa only [traceB] using result

variable (a b : G) {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}

/-- Two intersecting periodic lifts without a common nonidentity
period meet in a compact set and have no compact complementary closure. -/
theorem LocallyShortestRegularCut.compact_inter_no_compact_complement_of_trivial_periods
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (live : Function.Injective (fun j : ℤ => a^j))
    (trivial : ∀ i j : ℤ, a^i = b^j → a^i = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)
    (joinedA : (regularMidpointGraph v a S).Preconnected)
    (joinedB : (regularMidpointGraph v b U).Preconnected)
    (minA : LocallyShortestRegularCut v (regularCutSide v a S) p)
    (minB : LocallyShortestRegularCut v (regularCutSide v b U) q)
    (meet : (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q).Nonempty) :
    IsCompact (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q) ∧
      ∀ x ∈ (cutGeodesicTrace v 1 p ∪ cutGeodesicTrace v 1 q)ᶜ,
        ¬ IsCompact (closure (connectedComponentIn (cutGeodesicTrace v 1 p ∪ cutGeodesicTrace v 1 q)ᶜ x)) := by
  let _ : SimplyConnectedSpace (CosetCover v (1 : G)) := identityCover_simplyConnected v
  exact ⟨isCompact_regularCutGeodesicTraces_inter v a b trivial left right p q,fun x hx =>
    LocallyShortestRegularCut.no_compact_complement_component v p q dim minA minB
      (isPathConnected_cutGeodesicTrace v 1 p ⟨e⟩ joinedA).isConnected.2
      (isPathConnected_cutGeodesicTrace v 1 q ⟨d⟩ joinedB).isConnected.2 meet
      (not_isCompact_regularCutGeodesicTrace v a live e p) hx⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_complement_component
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.compact_inter_no_compact_complement_of_trivial_periods
