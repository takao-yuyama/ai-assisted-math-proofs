import WellNestedWordProblem.AnnulusSplitting.GeodesicSideComponents
import WellNestedWordProblem.AnnulusSplitting.OneEndedSides
import WellNestedWordProblem.AnnulusSplitting.TrackProperLine

/-! A finite graph walk on either side can be realized avoiding a compact
obstacle in the cover. The two sides can be joined through any sufficiently
far translate of a chosen crossed edge, meeting the track at its position
on that edge. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

noncomputable section

open Set SimpleGraph WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSideObstaclePaths {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

private abbrev liftVertexForPath (x : V × Geometry.Schreier.Vertex a) : CosetCover v a :=
  (fiberAtVertex v a x.1 x.2).val

local notation "L" => liftVertexForPath v a

private theorem liftedVertex_avoids_compact {C : Set (CosetCover v a)} {B : Finset (V × Geometry.Schreier.Vertex a)}
    (covers : ∀ z ∈ C, ∃ x ∈ B, activeVertex v a z x) {x : V × Geometry.Schreier.Vertex a} (hx : x ∉ B) :
    L x ∉ C := by
  intro hit
  obtain ⟨y, hy, active⟩ := covers _ hit
  exact hx (activeVertex_at_liftedVertex v a active ▸ hy)

private theorem liftedEdge_avoids_compact {C : Set (CosetCover v a)} {B : Finset (V × Geometry.Schreier.Vertex a)}
    (covers : ∀ z ∈ C, ∃ x ∈ B, activeVertex v a z x) {x y : V × Geometry.Schreier.Vertex a}
    (edge : (liftedGraph v a).Adj x y) (hx : x ∉ B) (hy : y ∉ B) (t : unitInterval) :
    liftedGraphEdgePath v a edge t ∉ C := by
  intro hit
  obtain ⟨z, hz, active⟩ := covers _ hit
  have has : (CutChart.edge edge).HasVertex z := CutChart.hasVertex_of_active (c := .edge edge) (t := t) active
  rcases has with rfl | rfl
  · exact hx hz
  · exact hy hz

private theorem joinedIn_side_sdiff_of_walk (p : CutEdge v a S → EdgePosition) (inside : Bool)
    {C : Set (CosetCover v a)} {B : Finset (V × Geometry.Schreier.Vertex a)}
    (covers : ∀ z ∈ C, ∃ x ∈ B, activeVertex v a z x)
    {x y : V × Geometry.Schreier.Vertex a} (w : (liftedGraph v a).Walk x y)
    (stays : ∀ z ∈ w.support, z ∈ cutVertexSide a S inside ∧ z ∉ B) :
    JoinedIn (cutGeodesicSide v a p inside \ C) (L x) (L y) := by
  classical
  induction w with
  | @nil u =>
    have atU := stays u (by simp)
    exact JoinedIn.refl ⟨(vertex_mem_cutGeodesicSide_iff v a p inside _).mpr atU.1,
      liftedVertex_avoids_compact v a covers atU.2⟩
  | @cons u w y edge rest ih =>
    have tail (z) (hz : z ∈ rest.support) := stays z (List.mem_cons_of_mem _ hz)
    have atU := stays u (by simp)
    have atW := tail w rest.start_mem_support
    have route : JoinedIn (cutGeodesicSide v a p inside \ C) (L u) (L w) := by
      refine ⟨liftedGraphEdgePath v a edge, fun t => ⟨?_, liftedEdge_avoids_compact v a covers edge atU.2 atW.2 t⟩⟩
      apply (realize_mem_cutGeodesicSide_iff v a p inside (.edge edge) t).mpr
      change onCutSide inside (cutGraphEdgeLevel v a p edge t)
      cases inside
      · have hu : u ∉ S := atU.1
        have hw : w ∉ S := atW.1
        norm_num [onCutSide, cutGraphEdgeLevel, hu, hw]
      · have hu : u ∈ S := atU.1
        have hw : w ∈ S := atW.1
        norm_num [onCutSide, cutGraphEdgeLevel, hu, hw]
    exact route.trans (ih tail)

open WellNestedWordProblem.GraphEnds in
/-- Far vertices on one side of a connected periodic track can be joined
along the geometric side while avoiding any given compact set. -/
theorem exists_regular_cut_geodesic_same_side_paths_avoiding
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) (p : RegularCutEdge v a S → EdgePosition)
    {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    ∃ F : Set (V × Geometry.Schreier.Vertex (1 : G)), F.Finite ∧
      ∀ (inside : Bool) (x y : V × Geometry.Schreier.Vertex (1 : G)),
        x ∈ cutVertexSide 1 (regularCutSide v a S) inside → y ∈ cutVertexSide 1 (regularCutSide v a S) inside →
        x ∉ F → y ∉ F → JoinedIn (cutGeodesicSide v 1 p inside \ C)
          (liftVertexForPath v 1 x) (liftVertexForPath v 1 y) := by
  obtain ⟨B, covers⟩ := finite_active_vertices v 1 compact
  obtain ⟨F, finite, paths⟩ := exists_regular_cut_same_side_walks_avoiding
    v a connected ambientEnd live cut joined e B
  refine ⟨F, finite, fun sign x y hx hy hxF hyF => ?_⟩
  obtain ⟨w, stayed⟩ := paths sign x y hx hy hxF hyF
  exact joinedIn_side_sdiff_of_walk v 1 p sign covers w stayed

open WellNestedWordProblem.GraphEnds in
/-- Enlarging a compact obstacle lets any two sufficiently far points on
one side of a periodic trace be joined on that side past the obstacle. -/
theorem exists_regular_cut_geodesic_same_side_paths_outside_compact
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) (p : RegularCutEdge v a S → EdgePosition)
    {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    ∃ D : Set (CosetCover v (1 : G)), IsCompact D ∧ C ⊆ D ∧
      ∀ (i : Bool) {x y : CosetCover v (1 : G)},
        x ∈ cutGeodesicSide v 1 p i \ D → y ∈ cutGeodesicSide v 1 p i \ D →
          JoinedIn (cutGeodesicSide v 1 p i \ C) x y := by
  obtain ⟨F, finite, joinVertices⟩ := exists_regular_cut_geodesic_same_side_paths_avoiding
    v a connected ambientEnd live cut joined e p compact
  obtain ⟨B, covers⟩ := finite_active_vertices v 1 compact
  obtain ⟨D, small, coverCharts⟩ := exists_compact_cover_of_charts_touching_vertices v (1 : G)
    (finite.union B.finite_toSet)
  have reaches (i : Bool) {x : CosetCover v (1 : G)} (hx : x ∈ cutGeodesicSide v 1 p i \ D) :
      ∃ z ∈ cutVertexSide 1 (regularCutSide v a S) i, z ∉ F ∧
        JoinedIn (cutGeodesicSide v 1 p i \ C) x (liftVertexForPath v 1 z) := by
    obtain ⟨c, t, rfl⟩ := exists_cutChart_realization v 1 dim x
    have misses (z : V × Geometry.Schreier.Vertex (1 : G)) (hz : c.HasVertex z) : z ∉ F ∪ (B : Set _) :=
      fun hit => hx.2 (coverCharts c hit hz (mem_range_self t))
    have outside (s : c.Param) : c.realize s ∉ C := by
      intro hit
      obtain ⟨z, hz, active⟩ := covers _ hit
      exact misses z (CutChart.hasVertex_of_active active) (Or.inr hz)
    have side := (realize_mem_cutGeodesicSide_iff v 1 p i c t).mp hx.1
    obtain ⟨z, hz, inSide⟩ := CutChart.exists_vertex_of_onCutSide v 1 p i c t side
    obtain ⟨s, endpoint⟩ := c.mem_range_of_has_active (z := liftVertexForPath v 1 z)
      (fun _ active => (activeVertex_at_liftedVertex v 1 active).symm ▸ hz)
    have endSide := (realize_mem_cutGeodesicSide_iff v 1 p i c s).mp
      (endpoint.symm ▸ (vertex_mem_cutGeodesicSide_iff v 1 p i z).mpr inSide)
    refine ⟨z, inSide, fun hit => misses z hz (Or.inl hit), endpoint ▸ ?_⟩
    refine ⟨(c.parameterPath t s).map c.realize.continuous, fun u => ⟨?_, outside _⟩⟩
    apply (realize_mem_cutGeodesicSide_iff v 1 p i c (c.parameterPath t s u)).mpr
    rw [c.parameterPath_level]
    exact onCutSide_interpolate i side endSide u
  refine ⟨C ∪ D, compact.union small, subset_union_left, fun i _ _ hx hy => ?_⟩
  obtain ⟨x, hxSide, hxF, hxPath⟩ := reaches i ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
  obtain ⟨y, hySide, hyF, hyPath⟩ := reaches i ⟨hy.1, fun h => hy.2 (Or.inr h)⟩
  exact hxPath.trans ((joinVertices i x y hxSide hySide hxF hyF).trans hyPath.symm)

open WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective in
/-- The graph paths through either tail yield continuous paths from far
vertices on opposite sides, avoiding any given compact set and meeting
the positioned track in one point on the chosen translated edge. -/
theorem exists_regular_cut_geodesic_paths_through_either_tail
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) (p : RegularCutEdge v a S → EdgePosition)
    {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    ∃ F : Set (V × Geometry.Schreier.Vertex (1 : G)), F.Finite ∧ ∃ R : ℤ,
    ∀ n, R ≤ n ∨ n ≤ -R → ∀ {x y : V × Geometry.Schreier.Vertex (1 : G)},
      x ∈ regularCutSide v a S → y ∉ regularCutSide v a S → x ∉ F → y ∉ F →
      let f := translateRegularMidpointGraph v a S n e
      let t : unitInterval := ⟨Geometry.NormalPattern.IdealTriangle.Projective.sideParameter (p f).val,
        (Geometry.NormalPattern.IdealTriangle.Projective.sideParameter_mem (p f).property).1.le, (Geometry.NormalPattern.IdealTriangle.Projective.sideParameter_mem (p f).property).2.le⟩
      ∃ w : Path (liftVertexForPath v 1 x) (liftVertexForPath v 1 y),
        range w ⊆ Cᶜ ∧ range w ∩ cutGeodesicTrace v 1 p = {liftedEdgePoint v 1 f.property.1 t} := by
  obtain ⟨B, covers⟩ := finite_active_vertices v 1 compact
  obtain ⟨F, finite, R, paths⟩ := exists_regular_cut_paths_through_either_tail
    v a connected ambientEnd live cut joined e B
  refine ⟨F, finite, R, fun n far x y hx hy hxF hyF => ?_⟩
  let f := translateRegularMidpointGraph v a S n e
  obtain ⟨u, w, hu, hw⟩ := paths n far hx hy hxF hyF
  obtain ⟨before, onBefore⟩ := joinedIn_side_sdiff_of_walk v 1 p true covers u hu
  obtain ⟨after, onAfter⟩ := joinedIn_side_sdiff_of_walk v 1 p false covers w hw
  let cross := liftedGraphEdgePath v 1 f.property.1
  have crossAvoids (r : unitInterval) : cross r ∉ C :=
    liftedEdge_avoids_compact v 1 covers f.property.1
      (hu _ u.end_mem_support).2 (hw _ w.start_mem_support).2 r
  let t : unitInterval := ⟨Geometry.NormalPattern.IdealTriangle.Projective.sideParameter (p f).val,
    (Geometry.NormalPattern.IdealTriangle.Projective.sideParameter_mem (p f).property).1.le, (Geometry.NormalPattern.IdealTriangle.Projective.sideParameter_mem (p f).property).2.le⟩
  have crossTrace (r : unitInterval) : cross r ∈ cutGeodesicTrace v 1 p ↔ r = t := by
    change liftedEdgePoint v 1 f.property.1 r ∈ cutGeodesicTrace v 1 p ↔ r = t
    rw [liftedEdgePoint_mem_cutGeodesicTrace_iff v 1 p f r]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨(before.trans cross).trans after, ?_, ?_⟩
  · rw [Path.trans_range, Path.trans_range]
    exact union_subset (union_subset (range_subset_iff.mpr (fun r => (onBefore r).2))
      (range_subset_iff.mpr crossAvoids)) (range_subset_iff.mpr (fun r => (onAfter r).2))
  · rw [Path.trans_range, Path.trans_range]
    change ((range before ∪ range cross) ∪ range after) ∩ cutGeodesicTrace v 1 p = {cross t}
    apply Subset.antisymm
    · rintro z ⟨hz, trace⟩
      rcases hz with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
      · exact (cutGeodesicSide_subset_compl v 1 p true (onBefore r).1 trace).elim
      · exact congrArg cross ((crossTrace r).mp trace)
      · exact (cutGeodesicSide_subset_compl v 1 p false (onAfter r).1 trace).elim
    · rintro z rfl
      exact ⟨Or.inl (Or.inr (mem_range_self t)), (crossTrace t).mpr rfl⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_cut_geodesic_paths_through_either_tail
