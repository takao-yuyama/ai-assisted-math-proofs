import WellNestedWordProblem.AnnulusSplitting.ComplementBoundary
import WellNestedWordProblem.AnnulusSplitting.GeodesicFrontier
import WellNestedWordProblem.AnnulusSplitting.GeodesicOverlap

/-! If connected distinct traces meet and a trace does not lie in the
other, then a transverse crossing or a common edge with a departing arc
witnesses the intersection. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusContactBranch {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

private theorem exists_not_locally_contained_at_intersection {E : Type} [TopologicalSpace E]
    {X Y : Set E} (closed : IsClosed X) (connected : IsPreconnected Y)
    (meet : (X ∩ Y).Nonempty) (proper : ¬ Y ⊆ X) :
    ∃ z ∈ X ∩ Y, ∀ O : Set E, IsOpen O → z ∈ O → ¬ O ∩ Y ⊆ X := by
  classical
  by_contra failure
  let Opens := {O : Set E // IsOpen O ∧ O ∩ Y ⊆ X}
  let U := ⋃ O : Opens, O.val
  have openU : IsOpen U := isOpen_iUnion fun O => O.property.1
  have contained : U ∩ Y ⊆ X := by
    rintro x ⟨hx, hy⟩
    obtain ⟨O, hO⟩ := mem_iUnion.mp hx
    exact O.property.2 ⟨hO, hy⟩
  have cover : Y ⊆ U ∪ Xᶜ := by
    intro x hy
    by_cases hx : x ∈ X
    · have neighborhood : ∃ O : Opens, x ∈ O.val := by
        by_contra none
        exact failure ⟨x, ⟨hx, hy⟩, fun O openO inO images => none ⟨⟨O, openO, images⟩, inO⟩⟩
      exact Or.inl (mem_iUnion.mpr neighborhood)
    · exact Or.inr hx
  have disjoint : Y ∩ (U ∩ Xᶜ) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ hx => hx.2.2 (contained ⟨hx.2.1, hx.1⟩))
  rcases (isPreconnected_iff_subset_of_disjoint.mp connected) U Xᶜ openU closed.isOpen_compl cover disjoint
    with first | last
  · exact proper (fun x hx => contained ⟨first hx, hx⟩)
  · obtain ⟨x, hx, hy⟩ := meet
    exact last hy hx

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a A → EdgePosition) (q : CutEdge v a B → EdgePosition)

local notation "X" => cutGeodesicTrace v a p
local notation "Y" => cutGeodesicTrace v a q
local notation "T" => cutNormalType v a B
local notation "Q" => projectivePositions (fun e => cutCoordinate v a e (q e))
local notation "FirstTrack" => cutNormalType v a A
local notation "P" => projectivePositions (fun e => cutCoordinate v a e (p e))

/-- In the absence of a transverse crossing, proper intersection of
connected traces gives a shared placed endpoint with an incident arc
of the second trace that leaves the first trace. -/
theorem exists_shared_endpoint_with_departing_arc_of_no_transverse_crossing
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (connected : IsPreconnected Y)
    (meet : (X ∩ Y).Nonempty) (proper : ¬ Y ⊆ X)
    (noTransverse : ∀ f : CoverCell v a 3, ¬ cutFaceChordsCross v a p q f) :
    ∃ (eA : CutEdge v a A) (eB : CutEdge v a B), (FirstTrack).realizeVertex P eA = (T).realizeVertex Q eB ∧
      ∃ g : CutGerm v a B, g.vertex = eB ∧ ¬ range ((T).realizeArc Q g) ⊆ X := by
  obtain ⟨z, hit, near⟩ := exists_not_locally_contained_at_intersection
    (isClosed_cutGeodesicTrace v a p) connected meet proper
  rcases cutGeodesicTrace_inter_at_vertex_or_face v a p q hit with ⟨eA, eB, left, right⟩ | ⟨f, active, layer⟩
  · exact ⟨eA, eB, left.trans right.symm, exists_incident_arc_not_subset_of_not_locally_contained
      v a p q (right.symm ▸ hit.1) (right.symm ▸ near)⟩
  rcases layer with cross | ⟨y, yIn, distinct⟩
  · exact (noTransverse f cross).elim
  let O := ⋂ i : f.base.val, {x | activeVertex v a x (liftedCellVertex v a f i)}
  have openO : IsOpen O := isOpen_iInter_of_finite (fun i : f.base.val => isOpen_activeVertex v a (liftedCellVertex v a f i))
  have inO : z ∈ O := mem_iInter.mpr active
  have inFace : O ⊆ range (f.realization (by decide)) :=
    fun _ h => mem_face_of_all_vertices_active v a dim (mem_iInter.mp h)
  have included := trace_subset_on_face_of_two_common_points v a p q f yIn ⟨hit, inFace inO⟩ distinct
  exact (near O openO inO (fun _ h => included ⟨h.2, inFace h.1⟩)).elim

open WellNestedWordProblem.GraphEnds in
/-- For two intersecting periodic axes with independent periods, an
intersection without a transverse crossing has a departing arc on a
common edge. -/
theorem exists_regular_shared_endpoint_with_departing_arc_of_no_transverse_crossing
    (b : G) {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (live : Function.Injective (fun n : ℤ => b ^ n))
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (joined : (regularMidpointGraph v b U).Preconnected) (d : RegularCutEdge v b U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)
    (meet : (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q).Nonempty)
    (noTransverse : ∀ f : CoverCell v (1 : G) 3, ¬ cutFaceChordsCross v 1 p q f) :
    ∃ (eA : RegularCutEdge v a S) (eB : RegularCutEdge v b U),
      (cutNormalType v 1 (regularCutSide v a S)).realizeVertex
          (projectivePositions (fun e => cutCoordinate v 1 e (p e))) eA =
        (cutNormalType v 1 (regularCutSide v b U)).realizeVertex
          (projectivePositions (fun e => cutCoordinate v 1 e (q e))) eB ∧
      ∃ g : CutGerm v 1 (regularCutSide v b U), g.vertex = eB ∧
        ¬ range ((cutNormalType v 1 (regularCutSide v b U)).realizeArc
          (projectivePositions (fun e => cutCoordinate v 1 e (q e))) g) ⊆ cutGeodesicTrace v 1 p := by
  have proper : ¬ cutGeodesicTrace v 1 q ⊆ cutGeodesicTrace v 1 p := by
    intro contained
    exact not_isCompact_regularCutGeodesicTrace v b live d q
      (inter_eq_right.mpr contained ▸ isCompact_regularCutGeodesicTraces_inter v a b trivial left right p q)
  exact exists_shared_endpoint_with_departing_arc_of_no_transverse_crossing v 1 p q dim
    (isPathConnected_cutGeodesicTrace v 1 q ⟨d⟩ joined).isConnected.2 meet proper noTransverse

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_shared_endpoint_with_departing_arc_of_no_transverse_crossing
