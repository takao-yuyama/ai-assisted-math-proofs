import WellNestedWordProblem.AnnulusSplitting.AffineDeckNesting
import WellNestedWordProblem.AnnulusSplitting.PeriodicOverlap
import WellNestedWordProblem.AnnulusSplitting.ConjugateAxis
import WellNestedWordProblem.AnnulusSplitting.GeometricAlternationDescent

/-! The compactness of a clipped fragment is independent of the marker
positions when the two pairs of cuts have finite common frontiers. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusClippedCompactnessReposition {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {A B C : Set (V × Geometry.Schreier.Vertex a)}

private theorem exists_chart_reposition_trace
    (p q : CutEdge v a A → EdgePosition) {z : CosetCover v a}
    (hit : z ∈ cutGeodesicTrace v a q) :
    ∃ (c : CutChart v a) (x y : c.Param), c.realize x = z ∧
      c.realize y ∈ cutGeodesicTrace v a p ∧ ∀ u, c.HasVertex u → activeVertex v a z u := by
  rw [cutGeodesicTrace_eq_projective_trace] at hit
  rcases hit with ⟨e, rfl⟩ | ⟨g, t, inside, rfl⟩
  · let c := CutChart.edge e.property.1
    let coordinate (r : EdgePosition) : c.Param :=
      ⟨sideParameter r.val, (sideParameter_mem r.property).1.le, (sideParameter_mem r.property).2.le⟩
    have first := (cutEdgeEnds v a A e).1
    have second := (cutEdgeEnds v a A e).2
    refine ⟨c, coordinate (q e), coordinate (p e), (geodesicVertex_eq_liftedEdgePoint v q e).symm,
      cutEdgePoint_mem_trace p e, ?_⟩
    intro u hu
    change u = e.val.1 ∨ u = e.val.2 at hu
    rcases hu with rfl | rfl
    · exact realizedVertex_active v a q first
    · exact realizedVertex_active v a q second
  · let N := cutNormalType v a A
    let P := projectivePositions (fun e => cutCoordinate v a e (p e))
    let Q := projectivePositions (fun e => cutCoordinate v a e (q e))
    obtain ⟨x, hx⟩ := N.realizeArc_mem_realization Q g rfl t
    obtain ⟨y, hy⟩ := N.realizeArc_mem_realization P g rfl t
    refine ⟨CutChart.face g.face, x, y, hx, ?_, fun u hu => realizedArc_active v a q g inside hu⟩
    change g.face.realization (by decide) y ∈ cutGeodesicTrace v a p
    rw [hy, cutGeodesicTrace_eq_projective_trace]
    exact Or.inr ⟨g, t, inside, rfl⟩

private theorem chart_side_iff_of_active_vertices_away_from_frontier {z : CosetCover v a}
    {c : CutChart v a} (x y : c.Param)
    (active : ∀ u, c.HasVertex u → activeVertex v a z u)
    (away : ∀ u, c.HasVertex u → u ∉ frontier (liftedGraph v a) B)
    (p q : CutEdge v a B → EdgePosition) (i : Bool) :
    c.realize x ∈ cutGeodesicSide v a q i ↔ c.realize y ∈ cutGeodesicSide v a p i := by
  classical
  obtain ⟨j, positive⟩ := exists_positive K (c.realize x).1
  let u := vertexAt v a (c.realize x) j
  have has : c.HasVertex u := CutChart.hasVertex_of_active (c := c) (t := x) (activeVertex_at v a positive)
  have agrees (w : V × Geometry.Schreier.Vertex a) (hw : c.HasVertex w) : u ∈ B ↔ w ∈ B := by
    by_cases same : u.1 = w.1
    · have equal := activeVertex_injective v a (active u has) (active w hw) same
      rw [equal]
    · by_contra separates
      exact away u has ⟨w, activeVertex_adj v a (active u has) (active w hw) same, separates⟩
  have only (r : CutEdge v a B → EdgePosition) (t : c.Param) :
      c.realize t ∈ cutGeodesicSide v a r i ↔ u ∈ cutVertexSide a B i := by
    have colour (j : Bool) (hu : u ∈ cutVertexSide a B j) (w : V × Geometry.Schreier.Vertex a) (hw : c.HasVertex w) :
        w ∈ cutVertexSide a B j := by
      cases j
      · exact fun inside => hu ((agrees w hw).mpr inside)
      · exact (agrees w hw).mp hu
    refine ⟨fun h => ?_, fun hu => c.realize_mem_side_of_all_vertices r i t (colour i hu)⟩
    by_contra missed
    have other : u ∈ cutVertexSide a B (!i) := by
      cases i
      · exact Classical.not_not.mp missed
      · exact missed
    have opposite := c.realize_mem_side_of_all_vertices r (!i) t (colour (!i) other)
    cases i
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v a r) opposite h
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v a r) h opposite
  exact (only q x).trans (only p y).symm

set_option maxHeartbeats 1200000 in
/-- A clipped trace remains compact under arbitrary new positions on
the same three cuts, provided the central and bounding cuts have finite
common frontiers. A new chart is supported either by the previous
compact fragment or by a vertex of one of the common frontiers. -/
theorem isCompact_clipped_cutTrace_of_reposition
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (p q : CutEdge v a A → EdgePosition)
    (pB qB : CutEdge v a B → EdgePosition) (pC qC : CutEdge v a C → EdgePosition) (i j : Bool)
    (finiteB : (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) B).Finite)
    (finiteC : (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) C).Finite)
    (compact : IsCompact (cutGeodesicTrace v a p ∩ (closure (cutGeodesicSide v a pB i) \ cutGeodesicSide v a pC j))) :
    IsCompact (cutGeodesicTrace v a q ∩ (closure (cutGeodesicSide v a qB i) \ cutGeodesicSide v a qC j)) := by
  classical
  obtain ⟨F, covers⟩ := finite_active_vertices v a compact
  let E := (F : Set (V × Geometry.Schreier.Vertex a)) ∪
    ((frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) B) ∪
      (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) C))
  obtain ⟨W, compactW, coversW⟩ := exists_compact_cover_of_charts_touching_vertices v a
    (F.finite_toSet.union (finiteB.union finiteC) : E.Finite)
  apply compactW.of_isClosed_subset
    ((isClosed_cutGeodesicTrace v a q).inter (isClosed_closure.sdiff (isOpen_cutGeodesicSide v a qC dim j)))
  rintro z ⟨onTrace, inB, offC⟩
  obtain ⟨c, x, y, eq, oldTrace, active⟩ := exists_chart_reposition_trace p q onTrace
  by_cases hasSupport : ∃ u ∈ E, c.HasVertex u
  · obtain ⟨u, hu, huChart⟩ := hasSupport
    exact coversW c hu huChart ⟨x, eq⟩
  · have avoid {T : Set (V × Geometry.Schreier.Vertex a)}
        (subset : (frontier (liftedGraph v a) A ∩ frontier (liftedGraph v a) T) ⊆ E)
        (u : V × Geometry.Schreier.Vertex a) (hu : c.HasVertex u) : u ∉ frontier (liftedGraph v a) T :=
      fun frontierT => hasSupport ⟨u, subset
        ⟨activeVertex_mem_frontier_of_mem_cutGeodesicTrace v a q onTrace (active u hu), frontierT⟩, hu⟩
    have sideB := chart_side_iff_of_active_vertices_away_from_frontier x y active
      (avoid (subset_union_left.trans subset_union_right)) pB qB (!i)
    have sideC := chart_side_iff_of_active_vertices_away_from_frontier x y active
      (avoid (subset_union_right.trans subset_union_right)) pC qC j
    have oldInB : c.realize y ∈ closure (cutGeodesicSide v a pB i) := by
      rw [closure_cutGeodesicSide_eq_compl_opposite pB dim i]
      rw [closure_cutGeodesicSide_eq_compl_opposite qB dim i] at inB
      exact fun opposite => inB (eq ▸ sideB.mpr opposite)
    have oldOffC : c.realize y ∉ cutGeodesicSide v a pC j := fun here => offC (eq ▸ sideC.mpr here)
    obtain ⟨w, hw, atOld⟩ := covers _ ⟨oldTrace, oldInB, oldOffC⟩
    exact (hasSupport ⟨w, Or.inl hw, CutChart.hasVertex_of_active atOld⟩).elim


omit [Fintype V] in
/-- A period and its conjugate with no common nonidentity power give
finite common frontier for a lifted cut and its deck pullback. -/
theorem finite_frontier_inter_regularCutSide_deckPullback
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S) (h : G)
    (trivial : ∀ m n : ℤ, a ^ m = ((MulAut.conj h).symm a) ^ n → a ^ m = 1) :
    (frontier (liftedGraph v 1) (regularCutSide v a S) ∩
      frontier (liftedGraph v 1) (translateVertex h ⁻¹' regularCutSide v a S)).Finite := by
  obtain ⟨W, cutW, shore⟩ := exists_finiteCut_conjugate_deckPullback v a h cut
  rw [← shore]
  exact finite_frontier_inter_regularCutSides v a _ trivial cut cutW

set_option maxHeartbeats 1400000 in
/-- The clipped fragment of an alternating orbit of a periodic cut
retains compactness under repositioning the markers. The only period
separation required is with the two adjacent translates. -/
theorem isCompact_clippedShoreBoundary_periodicCutSide_of_reposition
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (p q : CutEdge v a S → EdgePosition) (g : G) (i : Bool)
    (previous : ∀ m n : ℤ, a ^ m = ((MulAut.conj g).symm a) ^ n → a ^ m = 1)
    (next : ∀ m n : ℤ, a ^ m = ((MulAut.conj g⁻¹).symm a) ^ n → a ^ m = 1)
    (compact : IsCompact (clippedShoreBoundary
      (geometricDeckOrbit g (cutGeodesicSide v 1 (p ∘ projectRegularCutEdge v a) i)) 0)) :
    IsCompact (clippedShoreBoundary
      (geometricDeckOrbit g (cutGeodesicSide v 1 (q ∘ projectRegularCutEdge v a) i)) 0) := by
  let E (h : G) : CutEdge v 1 (translateVertex h ⁻¹' regularCutSide v a S) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet h) (identityDeckSheet_action h)
  let lift (r : CutEdge v a S → EdgePosition) := r ∘ projectRegularCutEdge v a
  let orbit (r : CutEdge v a S → EdgePosition) := geometricDeckOrbit g (cutGeodesicSide v 1 (lift r) i)
  have side (r : CutEdge v a S → EdgePosition) (n : ℤ) :
      orbit r n = cutGeodesicSide v 1 (lift r ∘ E (g ^ n)⁻¹) i :=
    cutGeodesicSide_deckPullback (lift r) (g ^ n)⁻¹ dim i
  have piece (r : CutEdge v a S → EdgePosition) :
      clippedShoreBoundary (orbit r) 0 = cutGeodesicTrace v 1 (lift r) ∩
        (closure (cutGeodesicSide v 1 (lift r ∘ E g) i) \
          cutGeodesicSide v 1 (lift r ∘ E g⁻¹) i) := by
    dsimp only [clippedShoreBoundary]
    rw [zero_sub, zero_add, show orbit r 0 = cutGeodesicSide v 1 (lift r) i from geometricDeckOrbit_zero _ _,
      closure_cutGeodesicSide_sdiff_eq_trace _ dim i, side r (-1), side r 1, zpow_neg_one, inv_inv, zpow_one]
  change IsCompact (clippedShoreBoundary (orbit p) 0) at compact
  change IsCompact (clippedShoreBoundary (orbit q) 0)
  rw [piece p] at compact
  rw [piece q]
  exact isCompact_clipped_cutTrace_of_reposition dim (lift p) (lift q)
    (lift p ∘ E g) (lift q ∘ E g) (lift p ∘ E g⁻¹) (lift q ∘ E g⁻¹) i i
      (finite_frontier_inter_regularCutSide_deckPullback cut g previous)
      (finite_frontier_inter_regularCutSide_deckPullback cut g⁻¹ next) compact

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.isCompact_clipped_cutTrace_of_reposition

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.isCompact_clippedShoreBoundary_periodicCutSide_of_reposition
