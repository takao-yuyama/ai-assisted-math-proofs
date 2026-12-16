import WellNestedWordProblem.AnnulusSplitting.TrackSegments
import Mathlib.Topology.Connected.Clopen

/-! The connected components of the half-level are indexed by the components
of the graph of crossed midpoints. Finite cuts give compact components. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackComponents : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {S : Set (V × Geometry.Schreier.Vertex a)}

/-- Points whose barycentric support contains a crossing in the component. -/
def componentRegion (C : (midpointGraph v a S).ConnectedComponent) : Set (CosetCover v a) :=
  {p | ∃ e ∈ C.supp, activeEdge v a S p e}

theorem isOpen_componentRegion (C : (midpointGraph v a S).ConnectedComponent) :
    IsOpen (componentRegion v a C) := by
  have eq : componentRegion v a C = ⋃ e ∈ C.supp, {p | activeEdge v a S p e} := by
    ext p
    simp [componentRegion]
  rw [eq]
  exact isOpen_biUnion fun e _ => isOpen_activeEdge v a S e

/-- The geometric part of the half-level corresponding to a midpoint component. -/
def track (C : (midpointGraph v a S).ConnectedComponent) : Set (CosetCover v a) :=
  halfLevel v a S ∩ componentRegion v a C

theorem mem_track_of_midpoint {C : (midpointGraph v a S).ConnectedComponent} {e : CutEdge v a S}
    (he : e ∈ C.supp) : cutMidpoint v a e ∈ track v a C :=
  ⟨cutMidpoint_half v a e, e, he, cutMidpoint_active v a e⟩

theorem exists_track_of_halfLevel {p : CosetCover v a} (hp : p ∈ halfLevel v a S) :
    ∃ C : (midpointGraph v a S).ConnectedComponent, p ∈ track v a C := by
  obtain ⟨e, he⟩ := exists_activeEdge v a S hp
  exact ⟨(midpointGraph v a S).connectedComponentMk e, hp, e, rfl, he⟩

private theorem componentRegion_unique (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    {C D : (midpointGraph v a S).ConnectedComponent} {p : CosetCover v a}
    (hc : p ∈ componentRegion v a C) (hd : p ∈ componentRegion v a D) : C = D := by
  obtain ⟨e, he, ep⟩ := hc
  obtain ⟨f, hf, fp⟩ := hd
  have eD : e ∈ D.supp := by
    rcases activeEdges_eq_or_adj v a S dim ep fp with eq | edge
    · exact eq.symm ▸ hf
    · exact (D.mem_supp_congr_adj edge).mpr hf
  exact ConnectedComponent.eq_of_common_vertex he eD

theorem isClosed_track (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (C : (midpointGraph v a S).ConnectedComponent) : IsClosed (track v a C) := by
  let others := ⋃ D ∈ ({D | D ≠ C} : Set (midpointGraph v a S).ConnectedComponent),
    componentRegion v a D
  have opens : IsOpen others := isOpen_biUnion fun D _ => isOpen_componentRegion v a D
  have eq : track v a C = halfLevel v a S \ others := by
    ext p
    constructor
    · rintro ⟨half, here⟩
      refine ⟨half, ?_⟩
      intro h
      obtain ⟨D, inequ, there⟩ := Set.mem_iUnion₂.mp h
      exact inequ (componentRegion_unique v a dim there here)
    · rintro ⟨half, none⟩
      obtain ⟨D, _, there⟩ := exists_track_of_halfLevel v a half
      have D_eq : D = C := by
        by_contra different
        exact none (Set.mem_iUnion₂.mpr ⟨D,different,there⟩)
      exact ⟨half,D_eq ▸ there⟩
  rw [eq]
  exact (isClosed_halfLevel v a S).sdiff opens

theorem isClopen_track_in_level (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (C : (midpointGraph v a S).ConnectedComponent) :
    IsClopen ((Subtype.val : halfLevel v a S → CosetCover v a) ⁻¹' track v a C) := by
  refine ⟨(isClosed_track v a dim C).preimage continuous_subtype_val, ?_⟩
  have eq : (Subtype.val : halfLevel v a S → CosetCover v a) ⁻¹' track v a C =
      Subtype.val ⁻¹' componentRegion v a C := by
    ext p
    exact ⟨fun h => h.2, fun h => ⟨p.property,h⟩⟩
  rw [eq]
  exact (isOpen_componentRegion v a C).preimage continuous_subtype_val

private theorem joinedIn_track_of_walk (C : (midpointGraph v a S).ConnectedComponent)
    {e f : CutEdge v a S} (w : (midpointGraph v a S).Walk e f) (he : e ∈ C.supp) :
    JoinedIn (track v a C) (cutMidpoint v a e) (cutMidpoint v a f) := by
  induction w with
  | nil => exact ⟨Path.refl _, fun _ => mem_track_of_midpoint v a he⟩
  | @cons x y z edge tail ih =>
    have hy : y ∈ C.supp := (C.mem_supp_congr_adj edge).mp he
    obtain ⟨p, hp⟩ := exists_path_between_adjacent_midpoints v a edge
    have joins : JoinedIn (track v a C) (cutMidpoint v a x) (cutMidpoint v a y) := by
      refine ⟨p, ?_⟩
      intro t
      obtain ⟨half, onEdge⟩ := hp t
      refine ⟨half, ?_⟩
      exact onEdge.elim (fun h => ⟨x,he,h⟩) (fun h => ⟨y,hy,h⟩)
    exact joins.trans (ih hy)

theorem isPathConnected_track (C : (midpointGraph v a S).ConnectedComponent) :
    IsPathConnected (track v a C) := by
  obtain ⟨e,he⟩ := C.nonempty_supp
  refine ⟨cutMidpoint v a e, mem_track_of_midpoint v a he, ?_⟩
  rintro p ⟨half,f,hf,active⟩
  have reaches : (midpointGraph v a S).Reachable e f :=
    ConnectedComponent.eq.mp (((C.mem_supp_iff e).mp he).trans ((C.mem_supp_iff f).mp hf).symm)
  obtain ⟨w⟩ := reaches
  have across := joinedIn_track_of_walk v a C w he
  obtain ⟨γ,ineq⟩ := exists_path_to_cutMidpoint v a half active
  have joined : JoinedIn (track v a C) p (cutMidpoint v a f) :=
    ⟨γ,fun t => ⟨(ineq t).1,f,hf,(ineq t).2⟩⟩
  exact across.trans joined.symm

theorem connectedComponentIn_eq_track (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    {C : (midpointGraph v a S).ConnectedComponent} {p : CosetCover v a}
    (hp : p ∈ track v a C) :
    connectedComponentIn (halfLevel v a S) p = track v a C := by
  apply le_antisymm
  · rw [connectedComponentIn_eq_image hp.1]
    rintro _ ⟨q,hq,rfl⟩
    exact (isClopen_track_in_level v a dim C).connectedComponent_subset hp hq
  · exact (isPathConnected_track v a C).isConnected.2.subset_connectedComponentIn
      hp Set.inter_subset_left

/-- A finite cut meets only finitely many lifted simplices, so its half-level is compact. -/
theorem isCompact_halfLevel (cut : FiniteCut (liftedGraph v a) S) :
    IsCompact (halfLevel v a S) := by
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let Cells := {c : CutEdge v a S × Finset V //
    c.2 ∈ K.faces ∧ c.1.val.1.1 ∈ c.2}
  let _ : Finite Cells := inferInstance
  let covered (c : Cells) := Set.range (v.liftFace c.property.1 c.property.2 c.val.1.val.1.2)
  have compact (c : Cells) : IsCompact (covered c) := by
    let _ : CompactSpace (simplex c.val.2) := isCompact_iff_compactSpace.mp (simplex_compact _)
    exact isCompact_range (v.liftFace c.property.1 c.property.2 c.val.1.val.1.2).continuous
  have contained : halfLevel v a S ⊆ ⋃ c : Cells, covered c := by
    intro p hp
    obtain ⟨e, active⟩ := exists_activeEdge v a S hp
    let cell := positiveSupport v a p
    let face := positiveSupport_face v a p
    have hi : e.val.1.1 ∈ cell := (mem_positiveSupport v a).mpr active.1.1
    let c : Cells := ⟨(e,cell),face,hi⟩
    refine Set.mem_iUnion.mpr ⟨c, ⟨⟨p.1.val, point_mem_supportSimplex v a p⟩,?_⟩⟩
    change v.liftFace face hi e.val.1.2 ⟨p.1.val, point_mem_supportSimplex v a p⟩ = p
    rw [← active.1.2]
    exact v.liftFace_at_point face (point_mem_supportSimplex v a p) active.1.1
  have h := (isCompact_iUnion compact).inter_right (isClosed_halfLevel v a S)
  rwa [Set.inter_eq_right.mpr contained] at h

theorem isCompact_track (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (cut : FiniteCut (liftedGraph v a) S) (C : (midpointGraph v a S).ConnectedComponent) :
    IsCompact (track v a C) := by
  have compact := (isCompact_halfLevel v a cut).inter_right (isClosed_track v a dim C)
  have inclus : track v a C ⊆ halfLevel v a S := fun _ h => h.1
  rwa [Set.inter_eq_right.mpr inclus] at compact

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
