import WellNestedWordProblem.AnnulusSplitting.GeodesicClosed
import WellNestedWordProblem.AnnulusSplitting.CutEdgeSide
import WNGraphFiniteCutReplacement

/-! A compact obstacle in the cover affects only finitely many crossed
edges and arcs. Midpoint walks avoiding those edges can be positioned
as paths in the trace outside the obstacle. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTraceObstacles {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)

local notation "s" => cutNormalType v a S
local notation "P" => projectivePositions (fun e => cutCoordinate v a e (p e))
local notation "Z" => cutGeodesicTrace v a p

theorem realizeVertex_mem_cutGeodesicTrace (e : CutEdge v a S) : (s).realizeVertex P e ∈ Z := by
  rw [cutGeodesicTrace_eq_projective_trace]
  exact Or.inl ⟨e,rfl⟩

theorem realizeArc_mem_cutGeodesicTrace (g : CutGerm v a S) (t : unitInterval) :
    (s).realizeArc P g t ∈ Z := by
  rw [cutGeodesicTrace_eq_projective_trace,(s).trace_eq_realizedPattern P]
  exact Or.inr (mem_iUnion.mpr ⟨g,mem_range_self t⟩)

/-- Every pattern vertex in a compact set, and the source of every arc
meeting that set, belongs to a single finite set of crossed edges. -/
theorem exists_finite_cut_edges_of_trace_pieces_meeting_compact
    {C : Set (CosetCover v a)} (compact : IsCompact C) :
    ∃ F : Set (CutEdge v a S), F.Finite ∧
      (∀ e : CutEdge v a S, (s).realizeVertex P e ∈ C → e ∈ F) ∧
      ∀ (g : CutGerm v a S) (t : unitInterval), (s).realizeArc P g t ∈ C → g.vertex ∈ F := by
  obtain ⟨N,cover⟩ := finite_active_vertices v a compact
  let _ := graphLocallyFinite v a
  let H := closedNeighborhood (liftedGraph v a) (N : Set (V × Geometry.Schreier.Vertex a))
  let F := {e : CutEdge v a S | e.val ∈ touchingEdges (liftedGraph v a) H}
  have small : F.Finite :=
    (touchingEdges_finite (liftedGraph v a) (closedNeighborhood_finite N.finite_toSet)).of_injOn
      (f := fun e : CutEdge v a S => e.val) (fun _ h => h) Subtype.val_injective.injOn
  refine ⟨F,small,?_,?_⟩
  · intro e hit
    obtain ⟨u,hu,active⟩ := cover _ hit
    let t : unitInterval := ⟨(P e).val,(P e).property.1.le,(P e).property.2.le⟩
    have atEdge : (cutEdgeCell v a S e).HasVertex u :=
      hasVertex_of_active_in_chart v a (by decide) (q := edgeParameter (cutEdgeCell v a S e).base t) active
    obtain ⟨first,last⟩ := cutEdgeEnds v a S e
    have either := LiftedCell.eq_end_of_hasVertex first last atEdge e.property.1.1.ne
    have inH : u ∈ H := mem_closedNeighborhood_of_mem hu
    refine ⟨e.property.1,?_⟩
    rcases either with same | same
    · exact Or.inl (same ▸ inH)
    · exact Or.inr (same ▸ inH)
  · intro g t hit
    obtain ⟨u,hu,active⟩ := cover _ hit
    obtain ⟨q,hq⟩ := (s).realizeArc_mem_realization P g rfl t
    have atFace : g.face.HasVertex u := hasVertex_of_active_in_chart v a (by decide) (q := q) (hq ▸ active)
    have touches : g.face ∈ touchingFaces v a (N : Set (V × Geometry.Schreier.Vertex a)) := ⟨u,hu,atFace⟩
    obtain ⟨i,j,first,last⟩ := (cutEdgeCell_incident_iff v a S).mp g.property
    exact ⟨g.vertex.property.1,Or.inl (first ▸ vertex_mem_closedNeighborhood_of_touchingFace v a touches i)⟩

/-- The vertices of a finite set of crossed edges and the closed arcs
starting there are contained in a compact subset of the cover. -/
theorem exists_compact_cover_of_trace_pieces_from_finite_edges
    {F : Set (CutEdge v a S)} (small : F.Finite) :
    ∃ L : Set (CosetCover v a), IsCompact L ∧
      (∀ e ∈ F, (s).realizeVertex P e ∈ L) ∧
      ∀ g : CutGerm v a S, g.vertex ∈ F → range ((s).realizeArc P g) ⊆ L := by
  let E := (fun e : CutEdge v a S => e.val.1) '' F
  let faces := touchingFaces v a E
  let region (f : CoverCell v a 3) := range (f.realization (by decide))
  have faceCompact (f : CoverCell v a 3) : IsCompact (region f) := by
    let _ : CompactSpace (simplex f.base.val) := isCompact_iff_compactSpace.mp (simplex_compact _)
    exact isCompact_range (f.realization (by decide)).continuous
  refine ⟨(s).realizeVertex P '' F ∪ ⋃ f ∈ faces, region f, (small.image _).isCompact.union
    ((touchingFaces_finite v a (small.image _)).isCompact_biUnion fun f _ => faceCompact f),
    fun e he => Or.inl (mem_image_of_mem _ he),?_⟩
  intro g hg y hy
  obtain ⟨t,rfl⟩ := hy
  have atFace := g.property.hasVertex (cutEdgeEnds v a S g.vertex).1
  have touches : g.face ∈ faces := ⟨g.vertex.val.1,mem_image_of_mem _ hg,atFace⟩
  exact Or.inr (mem_iUnion₂.mpr ⟨g.face,touches,(s).realizeArc_mem_realization P g rfl t⟩)

omit [Fintype V] in
theorem exists_cutGerm_of_midpoint_adj {e d : CutEdge v a S} (adj : (midpointGraph v a S).Adj e d) :
    ∃ g : CutGerm v a S, g.vertex = e ∧ ((s).other g).vertex = d := by
  obtain ⟨f,atE,atD⟩ := exists_common_face_of_midpoint_adj v a S adj
  let g : CutGerm v a S := ⟨(e,f),atE⟩
  have mate := (s).other_incidence g
  have different : ((s).other g).vertex ≠ e := fun h =>
    (s).other_edge g (congrArg (s).edge h)
  exact ⟨g,rfl,cutEdge_unique_other v a S atE mate atD different adj.ne.symm⟩

theorem joinedIn_trace_sdiff_of_cutGerm
    {C : Set (CosetCover v a)} (g : CutGerm v a S) (t : unitInterval)
    (outside : ∀ r, (s).realizeArc P g r ∉ C) :
    JoinedIn (Z \ C) ((s).realizeVertex P g.vertex) ((s).realizeArc P g t) := by
  let path := (s).realizeArc P g
  have joined : JoinedIn (Z \ C) (path 0) (path t) :=
    ⟨(edgeParameterPath 0 t).map path.continuous,fun r =>
      ⟨realizeArc_mem_cutGeodesicTrace v a p g _,outside _⟩⟩
  simpa only [path.source] using joined

/-- A midpoint walk avoiding the finitely many affected pieces gives a
geometric path in the trace outside the obstacle. -/
theorem joinedIn_trace_sdiff_of_midpoint_walk {C : Set (CosetCover v a)}
    {F : Set (CutEdge v a S)}
    (badVertex : ∀ e : CutEdge v a S, (s).realizeVertex P e ∈ C → e ∈ F)
    (badArc : ∀ (g : CutGerm v a S) (t : unitInterval), (s).realizeArc P g t ∈ C → g.vertex ∈ F)
    {e d : CutEdge v a S} (w : (midpointGraph v a S).Walk e d)
    (avoid : ∀ z ∈ w.support, z ∉ F) :
    JoinedIn (Z \ C) ((s).realizeVertex P e) ((s).realizeVertex P d) := by
  induction w with
  | @nil e =>
    exact JoinedIn.refl ⟨realizeVertex_mem_cutGeodesicTrace v a p e,fun hit =>
      avoid e (Walk.nil (G := midpointGraph v a S)).start_mem_support (badVertex e hit)⟩
  | @cons e d f adj tail ih =>
    obtain ⟨g,source,target⟩ := exists_cutGerm_of_midpoint_adj v a adj
    have notBad : g.vertex ∉ F := by
      rw [source]
      exact avoid _ (tail.cons adj).start_mem_support
    have arc := joinedIn_trace_sdiff_of_cutGerm v a p g 1 (fun t hit => notBad (badArc g t hit))
    rw [((s).realizeArc P g).target,source,target] at arc
    exact arc.trans (ih (fun z hz => avoid z (List.mem_cons_of_mem _ hz)))

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_finite_cut_edges_of_trace_pieces_meeting_compact
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.joinedIn_trace_sdiff_of_midpoint_walk
