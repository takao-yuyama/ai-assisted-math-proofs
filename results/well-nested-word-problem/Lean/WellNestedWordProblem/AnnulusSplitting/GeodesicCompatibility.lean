import WellNestedWordProblem.AnnulusSplitting.GeodesicSideComponents
import WellNestedWordProblem.AnnulusSplitting.MinimalEmbeddedPattern
import WellNestedWordProblem.AnnulusSplitting.TrackTree

/-! Disjoint or coincident positioned tracks yield compatible vertex
cuts. This allows the cyclic tree construction to use geodesic tracks
directly. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set SimpleGraph WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Tracks (edgeParameterPath)

noncomputable section

variable {V G A P : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable [TopologicalSpace A] [DiscreteTopology A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (s : NormalType (LiftIncidence v A) P) (p : P → Ioo (0 : ℝ) 1)

/-- A connected arc graph has a path-connected geometric realization. -/
theorem isPathConnected_trace (nonempty : Nonempty P) (connected : s.arcGraph.Preconnected) :
    IsPathConnected (s.trace p) := by
  rw [s.trace_eq_realizedPattern p]
  let Z := s.realizedPattern p
  have vertex (i : P) : s.realizeVertex p i ∈ Z := Or.inl (mem_range_self i)
  have arc (g : Germ (LiftIncidence v A) s.edge) : range (s.realizeArc p g) ⊆ Z :=
    fun z hz => Or.inr (mem_iUnion.mpr ⟨g,hz⟩)
  have joined {i j : P} (walk : s.arcGraph.Walk i j) :
      JoinedIn Z (s.realizeVertex p i) (s.realizeVertex p j) := by
    induction walk with
    | @nil u => exact JoinedIn.refl (vertex u)
    | cons edge _ ih =>
      obtain ⟨g,rfl,rfl⟩ := edge
      exact (show JoinedIn Z (s.realizeVertex p g.vertex) (s.realizeVertex p (s.other g).vertex) from
        ⟨s.realizeArc p g,fun t => arc g (mem_range_self t)⟩).trans ih
  obtain ⟨i⟩ := nonempty
  refine ⟨s.realizeVertex p i,vertex i,?_⟩
  intro z inZ
  have toVertex (j : P) : JoinedIn Z (s.realizeVertex p i) (s.realizeVertex p j) :=
    joined (connected i j).some
  rcases inZ with ⟨j,rfl⟩ | inArc
  · exact toVertex j
  · obtain ⟨g,hg⟩ := mem_iUnion.mp inArc
    let path := s.realizeArc p g
    obtain ⟨t,rfl⟩ := hg
    have toPoint : JoinedIn Z (path 0) (path t) :=
      ⟨(edgeParameterPath 0 t).map path.continuous,fun r => arc g (mem_range_self (edgeParameterPath 0 t r))⟩
    rw [path.source] at toPoint
    exact (toVertex g.vertex).trans toPoint

end

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.AnnulusSplitting.Presentation

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicCompatibility {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a A → EdgePosition) (q : CutEdge v a B → EdgePosition)

theorem isPathConnected_cutGeodesicTrace (nonempty : Nonempty (CutEdge v a A))
    (connected : (midpointGraph v a A).Preconnected) : IsPathConnected (cutGeodesicTrace v a p) := by
  rw [cutGeodesicTrace_eq_projective_trace]
  apply NormalType.isPathConnected_trace _ _ nonempty
  exact preconnected_arcGraph_of_cut_numbering (Equiv.refl _) (fun _ => rfl) connected

theorem exists_cutGeodesicSide_of_preconnected (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {Z : Set (CosetCover v a)} (connected : IsPreconnected Z) (outside : Z ⊆ (cutGeodesicTrace v a p)ᶜ) :
    ∃ inside, Z ⊆ cutGeodesicSide v a p inside := by
  have cover := compl_cutGeodesicTrace_eq_sides v a p dim
  have disj := Set.disjoint_iff_inter_eq_empty.mp (disjoint_cutGeodesicSides v a p)
  have sub : Z ⊆ cutGeodesicSide v a p true ∪ cutGeodesicSide v a p false := cover ▸ outside
  rcases (isPreconnected_iff_subset_of_disjoint.mp connected) _ _ (isOpen_cutGeodesicSide v a p dim true)
    (isOpen_cutGeodesicSide v a p dim false) sub (by rw [disj,inter_empty]) with left | right
  · exact ⟨true,left⟩
  · exact ⟨false,right⟩

/-- A single geodesic side disjoint from the other trace makes the two
vertex cuts compatible. -/
private theorem compatible_of_side_disjoint_trace (dim : ∀ F ∈ K.faces, F.card ≤ 3) (inside : Bool)
    (connected : IsPreconnected (cutGeodesicSide v a p inside))
    (outside : Disjoint (cutGeodesicSide v a p inside) (cutGeodesicTrace v a q)) : Compatible A B := by
  classical
  obtain ⟨b,chosen⟩ := exists_cutGeodesicSide_of_preconnected v a q dim connected
    (fun _ h t => Set.disjoint_left.mp outside h t)
  have sub : cutVertexSide a A inside ⊆ cutVertexSide a B b := fun x hx =>
    (vertex_mem_cutGeodesicSide_iff v a q b x).mp (chosen ((vertex_mem_cutGeodesicSide_iff v a p inside x).mpr hx))
  cases inside <;> cases b
  · exact Or.inr (Or.inr (Or.inl (compl_subset_compl.mp sub)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext x
    simp only [mem_union,mem_univ,iff_true]
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (sub h)
  · exact Or.inl (disjoint_left.mpr fun _ h => sub h)
  · exact Or.inr (Or.inl sub)

/-- Disjoint or equal geodesic traces of two cuts give compatible
vertex shores, provided the first cut's shores and second trace are
connected. The edge placements need not agree. -/
theorem compatible_of_disjoint_or_equal_cutGeodesicTraces (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (e : CutEdge v a A) (inside : ((liftedGraph v a).induce A).Preconnected)
    (outside : ((liftedGraph v a).induce Aᶜ).Preconnected)
    (connectedB : IsPreconnected (cutGeodesicTrace v a q))
    (geometry : Disjoint (cutGeodesicTrace v a p) (cutGeodesicTrace v a q) ∨
      cutGeodesicTrace v a p = cutGeodesicTrace v a q) : Compatible A B := by
  have left := (isPathConnected_cutGeodesicSide v a p true ⟨e.val.1,e.property.2.1⟩ inside).isConnected.2
  have right := (isPathConnected_cutGeodesicSide v a p false ⟨e.val.2,e.property.2.2⟩ outside).isConnected.2
  have disj := disjoint_cutGeodesicSides v a p
  rcases geometry with apart | same
  · obtain ⟨b,contained⟩ := exists_cutGeodesicSide_of_preconnected v a p dim connectedB
      (fun _ hx ha => Set.disjoint_left.mp apart ha hx)
    cases b
    · exact compatible_of_side_disjoint_trace v a p q dim true left (disj.mono_right contained)
    · exact compatible_of_side_disjoint_trace v a p q dim false right (disj.symm.mono_right contained)
  · have apart : Disjoint (cutGeodesicSide v a p true) (cutGeodesicTrace v a q) := by
      rw [← same]
      exact Set.disjoint_left.mpr (fun _ h => cutGeodesicSide_subset_compl v a p true h)
    exact compatible_of_side_disjoint_trace v a p q dim true left apart

variable {T : Type} {ev : T → G} (m : Marking ev)

include m in
/-- The cyclic splitting construction applies once the cuts obtained
by deck translation have connected placements that are disjoint from
the chosen placement or coincide with it. -/
theorem cyclicSplitting_of_compatible_regularCut_placements
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (baseConnected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (live : Function.Injective (fun z : ℤ => a^z)) (torsionFree : ∀ g : G, IsOfFinOrder g → g = 1)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (joined : (regularMidpointGraph v a S).Preconnected) (C : (regularMidpointGraph v a S).ConnectedComponent)
    (positions : RegularCutEdge v a S → EdgePosition)
    (orbit : ∀ g : G, let U := regularCutSide v a S
      let A := cutGeodesicTrace v 1 positions
      ∃ q : CutEdge v 1 (translateVertex g ⁻¹' U) → EdgePosition,
        IsPreconnected (cutGeodesicTrace v 1 q) ∧ (Disjoint A (cutGeodesicTrace v 1 q) ∨ A = cutGeodesicTrace v 1 q)) :
    CyclicSplitting G := by
  have connected := liftedGraph_preconnected v 1 m baseConnected loops
  have boundary := crossingEdges_eq_of_preconnected joined C
  obtain ⟨inside,outside⟩ := preconnected_sides_of_component_crossingEdges connected C boundary
  obtain ⟨e,_⟩ := C.nonempty_supp
  apply cyclicSplitting_of_compatible_regularCut_translates v m a baseConnected loops live torsionFree cut
  intro g
  obtain ⟨q,connectedB,geometry⟩ := orbit g
  exact compatible_of_disjoint_or_equal_cutGeodesicTraces v 1 positions q dim e inside outside connectedB geometry

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cyclicSplitting_of_compatible_regularCut_placements
