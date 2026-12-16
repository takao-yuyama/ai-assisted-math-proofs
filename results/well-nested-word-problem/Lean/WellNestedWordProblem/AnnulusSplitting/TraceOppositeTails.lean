import WellNestedWordProblem.AnnulusSplitting.SideObstaclePaths
import WellNestedWordProblem.AnnulusSplitting.TraceTails
import WellNestedWordProblem.AnnulusSplitting.InfiniteCorner
import WellNestedWordProblem.AnnulusSplitting.GeodesicOverlap
import WellNestedWordProblem.AnnulusSplitting.GeodesicCompatibility

/-! With four infinite vertex corners, the two tails of one periodic track
lie on different sides of the other. Otherwise the other side admits paths
far from the first track joining vertices of opposite signs. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTraceOppositeTails {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a b : G)
variable {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}
variable (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)

local notation "X" => cutGeodesicTrace v (1 : G) p
local notation "Y" => cutGeodesicTrace v (1 : G) q
local notation "W" => (X \ Y)
local notation "A" => regularCutSide v a S
local notation "B" => regularCutSide v b U

/-- Four infinite vertex corners imply that the trace of the first cut,
minus the trace of the second, has two noncompact complementary closures
in the trace, one on each side of the second cut. -/
theorem exists_regular_trace_tails_on_opposite_sides_of_infinite_corners
    (ambient : (liftedGraph v (1 : G)).Preconnected) (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (liveA : Function.Injective (fun n : ℤ => a ^ n))
    (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (joinA : (regularMidpointGraph v a S).Preconnected) (joinB : (regularMidpointGraph v b U).Preconnected)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U) (compact : IsCompact (X ∩ Y))
    (infinite : ∀ i j : Bool, (cutVertexSide 1 A i ∩ cutVertexSide 1 B j).Infinite) :
    ∃ xp ∈ W, ∃ xm ∈ W, ∃ bp bm : Bool,
      bp ≠ bm ∧ connectedComponentIn W xp ⊆ cutGeodesicSide v 1 q bp ∧
      connectedComponentIn W xm ⊆ cutGeodesicSide v 1 q bm ∧
      ¬ IsCompact (closure (connectedComponentIn W xp)) ∧
      ¬ IsCompact (closure (connectedComponentIn W xm)) ∧
      ∀ z, ¬ IsCompact (closure (connectedComponentIn W z)) →
        connectedComponentIn W z = connectedComponentIn W xp ∨ connectedComponentIn W z = connectedComponentIn W xm := by
  have tails := exists_regular_trace_tail_components v a liveA p cutA joinA e compact
  dsimp only at tails
  have eq : X \ (X ∩ Y) = W := by ext z; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [eq] at tails
  obtain ⟨_, _, xp, hxp, xm, hxm, _, _, noncompactP, noncompactM, classify, L, compactL, outsideL⟩ := tails
  have componentSide (x : CosetCover v (1 : G)) :
      ∃ side : Bool, connectedComponentIn W x ⊆ cutGeodesicSide v 1 q side :=
    exists_cutGeodesicSide_of_preconnected v 1 q dim isPreconnected_connectedComponentIn
      (fun _ h => (connectedComponentIn_subset W x h).2)
  obtain ⟨bp, onP⟩ := componentSide xp
  obtain ⟨bm, onM⟩ := componentSide xm
  refine ⟨xp, hxp, xm, hxm, bp, bm, ?_, onP, onM, noncompactP, noncompactM, classify⟩
  intro equal
  subst bm
  let other := !bp
  have opposite : Disjoint (cutGeodesicSide v 1 q bp) (cutGeodesicSide v 1 q other) := by
    cases bp
    · exact (disjoint_cutGeodesicSides v 1 q).symm
    · exact disjoint_cutGeodesicSides v 1 q
  have avoidsTrace : cutGeodesicSide v 1 q other \ L ⊆ Xᶜ := by
    rintro z ⟨inSide, outL⟩ inX
    have inW : z ∈ W := ⟨inX, cutGeodesicSide_subset_compl v 1 q other inSide⟩
    obtain ⟨_, _, lifted⟩ := outsideL z inW outL
    rcases lifted with ⟨_, plus⟩ | ⟨_, minus⟩
    · exact Set.disjoint_left.mp opposite (onP plus) inSide
    · exact Set.disjoint_left.mp opposite (onM minus) inSide
  obtain ⟨F, finite, connectFar⟩ := exists_regular_cut_geodesic_same_side_paths_avoiding
    v b ambient oneEnd liveB cutB joinB d q compactL
  obtain ⟨x, ⟨hxA, hxB⟩, hxF⟩ := ((infinite true other).sdiff finite).nonempty
  obtain ⟨y, ⟨hyA, hyB⟩, hyF⟩ := ((infinite false other).sdiff finite).nonempty
  obtain ⟨w, insideW⟩ := connectFar other x y hxB hyB hxF hyF
  obtain ⟨i, oneSide⟩ := exists_cutGeodesicSide_of_preconnected v 1 p dim
    (isPreconnected_range w.continuous) (range_subset_iff.mpr (fun t => avoidsTrace (insideW t)))
  cases i
  · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 p)
      ((vertex_mem_cutGeodesicSide_iff v 1 p true x).mpr hxA) (oneSide ⟨0, w.source⟩)
  · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 p)
      (oneSide ⟨1, w.target⟩) ((vertex_mem_cutGeodesicSide_iff v 1 p false y).mpr hyA)

/-- Transverse locally shortest periodic axes with independent periods
have their two trace tails on opposite sides of the other axis. -/
theorem exists_regular_trace_tails_on_opposite_sides_of_transverse_crossing
    (ambient : (liftedGraph v (1 : G)).Preconnected) (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (liveA : Function.Injective (fun n : ℤ => a ^ n))
    (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (joinA : (regularMidpointGraph v a S).Preconnected) (joinB : (regularMidpointGraph v b U).Preconnected)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (minA : LocallyShortestRegularCut v A p) (minB : LocallyShortestRegularCut v B q)
    {f : CoverCell v (1 : G) 3} (cross : cutFaceChordsCross v 1 p q f) :
    ∃ xp ∈ W, ∃ xm ∈ W, ∃ bp bm : Bool,
      bp ≠ bm ∧ connectedComponentIn W xp ⊆ cutGeodesicSide v 1 q bp ∧
      connectedComponentIn W xm ⊆ cutGeodesicSide v 1 q bm ∧
      ¬ IsCompact (closure (connectedComponentIn W xp)) ∧
      ¬ IsCompact (closure (connectedComponentIn W xm)) ∧
      ∀ z, ¬ IsCompact (closure (connectedComponentIn W z)) →
        connectedComponentIn W z = connectedComponentIn W xp ∨ connectedComponentIn W z = connectedComponentIn W xm := by
  obtain ⟨both, left, right, neither⟩ := infinite_regularCutCorners_of_transverse_crossing
    v a b trivial cutA cutB p q minA minB cross
  refine exists_regular_trace_tails_on_opposite_sides_of_infinite_corners v a b p q ambient oneEnd
    dim liveA liveB cutA cutB joinA joinB e d (isCompact_regularCutGeodesicTraces_inter v a b trivial cutA cutB p q) ?_
  intro i j
  cases i <;> cases j
  · exact neither
  · simpa only [cutVertexSide, Bool.false_eq_true, ite_false, ite_true, inter_comm, Set.sdiff_eq]
      using right
  · exact left
  · exact both

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_trace_tails_on_opposite_sides_of_transverse_crossing
