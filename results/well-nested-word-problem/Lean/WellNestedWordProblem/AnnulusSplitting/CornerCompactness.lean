import WellNestedWordProblem.AnnulusSplitting.ComplementContact
import WellNestedWordProblem.AnnulusSplitting.TraceOppositeTails

/-! If a vertex corner and the common frontier are finite, the whole
geometric corner lies in finitely many lifted simplices. Thus a nonempty
geometric corner of intersecting locally shortest axes has infinitely
many vertices. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCornerCompactness {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)
variable {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a A → EdgePosition) (q : CutEdge v a B → EdgePosition)

omit [Fintype V] in
/-- Distinct vertices of a closed lifted simplex are adjacent in the lifted graph. -/
theorem CutChart.adj_of_hasVertices {c : CutChart v a} {x y : V × Geometry.Schreier.Vertex a}
    (hx : c.HasVertex x) (hy : c.HasVertex y) (distinct : x ≠ y) : (liftedGraph v a).Adj x y := by
  cases c with
  | vertex u => exact (distinct ((show x = u from hx).trans (show y = u from hy).symm)).elim
  | edge adj =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (distinct rfl).elim
    · exact adj
    · exact adj.symm
    · exact (distinct rfl).elim
  | face f =>
    let i : f.base.val := ⟨x.1, hx.member⟩
    let j : f.base.val := ⟨y.1, hy.member⟩
    have first : liftedCellVertex v a f i = x := Prod.ext rfl hx.sheet
    have last : liftedCellVertex v a f j = y := Prod.ext rfl hy.sheet
    have different : i ≠ j := fun same => distinct (first.symm.trans (same ▸ last))
    exact first ▸ last ▸ liftedCellVertex_adj v a different

omit [Fintype V] [DecidableEq V] in
private theorem across_cut_of_across_vertex_side {S : Set (V × Geometry.Schreier.Vertex a)}
    (side : Bool) {x y : V × Geometry.Schreier.Vertex a}
    (different : ¬ (x ∈ cutVertexSide a S side ↔ y ∈ cutVertexSide a S side)) : ¬ (x ∈ S ↔ y ∈ S) := by
  cases side
  · exact fun h => different (not_congr h)
  · exact different

/-- A finite vertex corner with finite common frontier is contained in a
compact union of closed charts, including all nonvertex points. -/
theorem exists_compact_cover_of_finite_vertex_corner (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (finiteFrontier : (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) B).Finite)
    (i j : Bool) (finite : (cutVertexSide a A i ∩ cutVertexSide a B j).Finite) :
    ∃ C : Set (CosetCover v a), IsCompact C ∧
      cutGeodesicSide v a p i ∩ cutGeodesicSide v a q j ⊆ C := by
  classical
  let F := (cutVertexSide a A i ∩ cutVertexSide a B j) ∪ (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) B)
  obtain ⟨C, compact, covers⟩ := exists_compact_cover_of_charts_touching_vertices v a (F := F) (finite.union finiteFrontier)
  refine ⟨C, compact, fun z h => ?_⟩
  obtain ⟨c, t, rfl⟩ := exists_cutChart_realization v a dim z
  let U := cutVertexSide a A i
  let W := cutVertexSide a B j
  have has (x : V × Geometry.Schreier.Vertex a) (hx : c.HasVertex x) (hF : x ∈ F) : c.realize t ∈ C :=
    covers c hF hx (mem_range_self t)
  by_cases both : ∃ x, c.HasVertex x ∧ x ∈ U ∩ W
  · obtain ⟨x, hx, same⟩ := both
    exact has x hx (Or.inl same)
  obtain ⟨x, hx, xU⟩ := CutChart.exists_vertex_of_onCutSide v a p i c t
    ((realize_mem_cutGeodesicSide_iff v a p i c t).mp h.1)
  obtain ⟨y, hy, yW⟩ := CutChart.exists_vertex_of_onCutSide v a q j c t
    ((realize_mem_cutGeodesicSide_iff v a q j c t).mp h.2)
  have xW : x ∉ W := fun inside => both ⟨x, hx, xU, inside⟩
  have yU : y ∉ U := fun inside => both ⟨y, hy, inside, yW⟩
  have verge : (liftedGraph v a).Adj x y := CutChart.adj_of_hasVertices v a hx hy (fun equal => yU (equal ▸ xU))
  exact has x hx (Or.inr ⟨⟨y, verge, across_cut_of_across_vertex_side a i (fun iff => yU (iff.mp xU))⟩,
    ⟨y, verge, across_cut_of_across_vertex_side a j (fun iff => xW (iff.mpr yW))⟩⟩)

/-- A connected set avoiding the trace stays on the side of any one of
its points. -/
theorem subset_geodesicSide_of_preconnected (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {Z : Set (CosetCover v a)} (connected : IsPreconnected Z) (outside : Z ⊆ (cutGeodesicTrace v a p)ᶜ)
    {x : CosetCover v a} (hx : x ∈ Z) (i : Bool) (side : x ∈ cutGeodesicSide v a p i) :
    Z ⊆ cutGeodesicSide v a p i := by
  obtain ⟨s, all⟩ := exists_cutGeodesicSide_of_preconnected v a p dim connected outside
  have hx' := all hx
  have different := Set.disjoint_left.mp (disjoint_cutGeodesicSides v a p)
  cases i <;> cases s
  · exact all
  · exact (different hx' side).elim
  · exact (different side hx').elim
  · exact all

/-- A nonempty geometric corner has infinitely many vertices if the
common frontier is finite and every complementary component is noncompact. -/
theorem infinite_vertex_corners_of_nonempty_geodesic_corners (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (finiteFrontier : (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) B).Finite)
    (noCompact : ∀ x ∈ (cutGeodesicTrace v a p ∪ cutGeodesicTrace v a q)ᶜ,
      ¬ IsCompact (closure (connectedComponentIn (cutGeodesicTrace v a p ∪ cutGeodesicTrace v a q)ᶜ x)))
    (nonempty : ∀ i j : Bool, (cutGeodesicSide v a p i ∩ cutGeodesicSide v a q j).Nonempty) :
    ∀ i j : Bool, (cutVertexSide a A i ∩ cutVertexSide a B j).Infinite := by
  let _ := t2Space_cover v a
  intro i j small
  let Ω := (cutGeodesicTrace v a p ∪ cutGeodesicTrace v a q)ᶜ
  obtain ⟨x, inA, inB⟩ := nonempty i j
  have hx : x ∈ Ω := fun h => h.elim (cutGeodesicSide_subset_compl v a p i inA)
    (cutGeodesicSide_subset_compl v a q j inB)
  let Z := connectedComponentIn Ω x
  have avoidA : Z ⊆ (cutGeodesicTrace v a p)ᶜ := fun _ hz hit => connectedComponentIn_subset Ω x hz (Or.inl hit)
  have avoidB : Z ⊆ (cutGeodesicTrace v a q)ᶜ := fun _ hz hit => connectedComponentIn_subset Ω x hz (Or.inr hit)
  have left : Z ⊆ cutGeodesicSide v a p i := subset_geodesicSide_of_preconnected v a p dim
    isPreconnected_connectedComponentIn avoidA (mem_connectedComponentIn hx) i inA
  have right : Z ⊆ cutGeodesicSide v a q j := subset_geodesicSide_of_preconnected v a q dim
    isPreconnected_connectedComponentIn avoidB (mem_connectedComponentIn hx) j inB
  obtain ⟨C, compact, contains⟩ := exists_compact_cover_of_finite_vertex_corner v a p q dim finiteFrontier i j small
  exact noCompact x hx (compact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hz => contains ⟨left hz, right hz⟩) compact.isClosed))

variable (b : G) {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}

/-- For independent-period minimal axes with nonempty geometric corners,
the four vertex corners are infinite, including at nontransverse contact. -/
theorem infinite_regularCutCorners_of_nonempty_geodesic_corners
    [SimplyConnectedSpace (Presentation.RegularCover v)] (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)
    (joinA : (regularMidpointGraph v a S).Preconnected) (joinB : (regularMidpointGraph v b U).Preconnected)
    (minA : LocallyShortestRegularCut v (regularCutSide v a S) p)
    (minB : LocallyShortestRegularCut v (regularCutSide v b U) q)
    (meet : (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q).Nonempty)
    (nonempty : ∀ i j : Bool, (cutGeodesicSide v 1 p i ∩ cutGeodesicSide v 1 q j).Nonempty) :
    ∀ i j : Bool, (cutVertexSide 1 (regularCutSide v a S) i ∩ cutVertexSide 1 (regularCutSide v b U) j).Infinite :=
  infinite_vertex_corners_of_nonempty_geodesic_corners v 1 p q dim
    (finite_frontier_inter_regularCutSides v a b trivial left right)
    (LocallyShortestRegularCut.compact_inter_no_compact_complement_of_trivial_periods v a b dim live trivial
      left right e d p q joinA joinB minA minB meet).2 nonempty

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.infinite_regularCutCorners_of_nonempty_geodesic_corners
