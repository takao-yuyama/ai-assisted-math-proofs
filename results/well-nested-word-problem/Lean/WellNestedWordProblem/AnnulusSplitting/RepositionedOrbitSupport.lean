import WellNestedWordProblem.AnnulusSplitting.PreservingSupport
import WellNestedWordProblem.AnnulusSplitting.PerturbedAlternatingOrbit

/-! Changing the positions of the markers keeps the projected vertex
shore. Its crossing edges are still supported by markers on the
frontier of the projected periodic union. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusRepositionedOrbitSupport {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "D" => liftedGraph v (1 : G)
local notation "π" => projectRegularCutEdge v a
private abbrev regularVertexPoint (v : Voltage K G) (x : Vertex) : Cover :=
  (fiberAtVertex v 1 x.1 x.2).val

private theorem vertex_mem_periodicCutSide_iff (p q : CutEdge v a S → EdgePosition)
    (g : G) (i : Bool) (x : Vertex) :
    regularVertexPoint v x ∈ periodicCutSide p g i ↔ regularVertexPoint v x ∈ periodicCutSide q g i := by
  change (fiberAtVertex v 1 (translateVertex g x).1 (translateVertex g x).2).val ∈
    cutGeodesicSide v 1 (p ∘ π) i ↔
    (fiberAtVertex v 1 (translateVertex g x).1 (translateVertex g x).2).val ∈
      cutGeodesicSide v 1 (q ∘ π) i
  rw [vertex_mem_cutGeodesicSide_iff, vertex_mem_cutGeodesicSide_iff]

set_option maxHeartbeats 1500000 in
/-- Local finiteness of a family of translated sides depends only on
their vertex shores. Every simplex meeting a side has a vertex in it. -/
theorem locallyFinite_periodicCutSide_of_reposition
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p q : CutEdge v a S → EdgePosition)
    (move : ℤ → G) (i : Bool) (finite : LocallyFinite (fun n => periodicCutSide p (move n) i)) :
    LocallyFinite (fun n => periodicCutSide q (move n) i) := by
  let _ := graphLocallyFinite v (1 : G)
  intro z
  obtain ⟨j, positive⟩ := exists_positive K z.1
  let x := vertexAt v 1 z j
  let U : Set Cover := {w | activeVertex v 1 w x}
  let F := closedNeighborhood D {x}
  have finiteF : F.Finite := closedNeighborhood_finite (finite_singleton x)
  refine ⟨U, (isOpen_activeVertex v 1 x).mem_nhds (activeVertex_at v 1 positive),
    (finiteF.biUnion (fun y _ => finite.point_finite (regularVertexPoint v y))).subset ?_⟩
  rintro n ⟨w, hit, active⟩
  let E : CutEdge v 1 (translateVertex (move n) ⁻¹' regularCutSide v a S) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet (move n)) (identityDeckSheet_action (move n))
  have side : periodicCutSide q (move n) i = cutGeodesicSide v 1 ((q ∘ π) ∘ E) i :=
    cutGeodesicSide_deckPullback (q ∘ π) (move n) dim i
  change w ∈ periodicCutSide q (move n) i at hit
  rw [side] at hit
  obtain ⟨c, t, rfl⟩ := exists_cutChart_realization v 1 dim w
  obtain ⟨y, inChart, inSide⟩ := CutChart.exists_vertex_of_onCutSide v 1 ((q ∘ π) ∘ E) i c t
    ((realize_mem_cutGeodesicSide_iff v 1 ((q ∘ π) ∘ E) i c t).mp hit)
  have nearby : y ∈ F := by
    by_cases same : x = y
    · exact mem_closedNeighborhood_of_mem (same ▸ mem_singleton x)
    · exact mem_closedNeighborhood_of_adj (mem_singleton x)
        (CutChart.adj_of_hasVertices v 1 (CutChart.hasVertex_of_active active) inChart same)
  refine mem_iUnion₂.mpr ⟨y, nearby, (vertex_mem_periodicCutSide_iff p q (move n) i y).mpr ?_⟩
  rw [side]
  exact (vertex_mem_cutGeodesicSide_iff v 1 ((q ∘ π) ∘ E) i y).mpr inSide

/-- The vertex shore of the descended periodic union does not depend
on the positions chosen for the cut edges. -/
theorem projected_periodicCutSide_vertexShore_eq
    (p q : CutEdge v a S → EdgePosition) (g : G) (i : Bool) :
    let P := v.mapTotalSheet (identityCosetToCoset g)
    let vertexPoint (x : V × Geometry.Schreier.Vertex g) := (fiberAtVertex v g x.1 x.2).val
    vertexPoint ⁻¹' (P '' ⋃ n : ℤ, periodicCutSide p (g ^ n)⁻¹ i) =
      vertexPoint ⁻¹' (P '' ⋃ n : ℤ, periodicCutSide q (g ^ n)⁻¹ i) := by
  let P := v.mapTotalSheet (identityCosetToCoset g)
  ext x
  let y : Vertex := (x.1, Geometry.Schreier.vertex 1 x.2.out)
  have eq : P (regularVertexPoint v y) = (fiberAtVertex v g x.1 x.2).val := by
    change (fiberAtVertex v g x.1 (Geometry.Schreier.vertex g x.2.out)).val = _
    rw [show Geometry.Schreier.vertex g x.2.out = x.2 from Quotient.out_eq x.2]
  change (fiberAtVertex v g x.1 x.2).val ∈ P '' (⋃ n : ℤ, periodicCutSide p (g ^ n)⁻¹ i) ↔
    (fiberAtVertex v g x.1 x.2).val ∈ P '' (⋃ n : ℤ, periodicCutSide q (g ^ n)⁻¹ i)
  rw [← eq]
  -- Use the full preimage of each projected union.
  change regularVertexPoint v y ∈ P ⁻¹' (P '' ⋃ n, geometricDeckOrbit g (cutGeodesicSide v 1 (p ∘ π) i) n) ↔
    regularVertexPoint v y ∈ P ⁻¹' (P '' ⋃ n, geometricDeckOrbit g (cutGeodesicSide v 1 (q ∘ π) i) n)
  rw [preimage_image_union_geometricDeckOrbit, preimage_image_union_geometricDeckOrbit]
  simp only [mem_iUnion, geometricDeckOrbit]
  exact exists_congr (fun n => vertex_mem_periodicCutSide_iff p q (g ^ n)⁻¹ i y)

set_option maxHeartbeats 1700000 in
/-- The frontier of a descended locally finite open orbit comes from
the frontier on the initial side outside the whole orbit. -/
theorem frontier_image_union_geometricDeckOrbit (g : G) (O : Set Cover) (openO : IsOpen O)
    (finite : LocallyFinite (geometricDeckOrbit g O)) :
    let P := v.mapTotalSheet (identityCosetToCoset g)
    let U := ⋃ n, geometricDeckOrbit g O n
    IsOpen (P '' U) ∧ _root_.frontier (P '' U) = P '' (closure O \ U) := by
  let P := v.mapTotalSheet (identityCosetToCoset g)
  let U := ⋃ n, geometricDeckOrbit g O n
  obtain ⟨continuousP, openP, onto⟩ := mapTotalSheet_identityCosetToCoset_properties (v := v) g
  have openU : IsOpen U := isOpen_iUnion fun n => openO.preimage (continuous_mapTotalSheet_deck (g ^ n)⁻¹)
  refine ⟨openP _ openU, ?_⟩
  have lift : P ⁻¹' _root_.frontier (P '' U) = _root_.frontier U := by
    rw [openP.preimage_frontier_eq_frontier_preimage continuousP, preimage_image_union_geometricDeckOrbit]
  rw [← image_preimage_eq (_root_.frontier (P '' U)) onto, lift, _root_.frontier, openU.interior_eq,
    finite.closure_iUnion]
  let f (n : ℤ) := regularDeckHomeomorph v (g ^ n)
  have sideMove (n k : ℤ) : f k '' geometricDeckOrbit g O n = geometricDeckOrbit g O (n + k) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (geometricDeckOrbit_shift g O n k y).mpr hy
    · intro hz
      refine ⟨(f k).symm z, (geometricDeckOrbit_shift g O n k ((f k).symm z)).mp ?_, (f k).apply_symm_apply z⟩
      change f k ((f k).symm z) ∈ geometricDeckOrbit g O (n + k)
      rwa [(f k).apply_symm_apply]
  have initial (n : ℤ) : f n '' O = geometricDeckOrbit g O n := by
    simpa only [geometricDeckOrbit_zero, zero_add] using sideMove 0 n
  have stable (n : ℤ) : f n '' U = U := by
    rw [Set.image_iUnion]
    simp_rw [sideMove]
    ext z
    constructor
    · rintro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨k + n, hk⟩
    · rintro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨k - n, by rwa [sub_add_cancel]⟩
  have move (n : ℤ) : f n '' (closure O \ U) = closure (geometricDeckOrbit g O n) \ U := by
    rw [Set.image_sdiff (f n).injective, (f n).image_closure, initial, stable]
  have same (n : ℤ) (z : Cover) : P (f n z) = P z :=
    congrArg (fun t => (⟨z.1, t⟩ : CosetCover v g)) (identityCosetToCoset_translate_zpow g n z.2)
  ext w
  constructor
  · rintro ⟨z, ⟨on, off⟩, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp on
    obtain ⟨y, inside, rfl⟩ := (move n).symm ▸ (show z ∈ closure (geometricDeckOrbit g O n) \ U from ⟨hn, off⟩)
    exact ⟨y, inside, (same n y).symm⟩
  · rintro ⟨z, ⟨on, off⟩, rfl⟩
    exact ⟨z, ⟨mem_iUnion.mpr ⟨0, by simpa only [geometricDeckOrbit_zero] using on⟩, off⟩, rfl⟩

set_option maxHeartbeats 2100000 in
/-- Each edge crossing the projected vertex shore is supported by a
marker of the initial trace outside every open side of the orbit. -/
theorem periodicCutSide_crossing_support
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p : CutEdge v a S → EdgePosition)
    (g : G) (i : Bool) (finite : LocallyFinite (fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ i)) :
    let r := p ∘ π
    let P := v.mapTotalSheet (identityCosetToCoset g)
    let U := ⋃ n : ℤ, periodicCutSide p (g ^ n)⁻¹ i
    let W := (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹' (P '' U)
    let marks := {e : RegularCutEdge v a S | cutEdgePoint r e ∉ U}
    let project (e : RegularCutEdge v a S) :=
      (cutEdgeCell v 1 (regularCutSide v a S) e).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
    range (cutNormalType v g W).edge ⊆ project '' marks := by
  let r := p ∘ π
  let P := v.mapTotalSheet (identityCosetToCoset g)
  let O := cutGeodesicSide v 1 r i
  let U := ⋃ n : ℤ, geometricDeckOrbit g O n
  let W := (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹' (P '' U)
  obtain ⟨openU, frontierEq⟩ := frontier_image_union_geometricDeckOrbit g O
    (isOpen_cutGeodesicSide v 1 r dim i) finite
  change range (cutNormalType v g W).edge ⊆ (fun e : RegularCutEdge v a S =>
    (cutEdgeCell v 1 (regularCutSide v a S) e).mapSheet
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g)) ''
        {e : RegularCutEdge v a S | cutEdgePoint r e ∉ U}
  rintro _ ⟨e, rfl⟩
  obtain ⟨t, hit⟩ := edge_hits_frontier_of_crossing g openU e.property.1
    (fun same => e.property.2.2 (same.mp e.property.2.1))
  rw [frontierEq] at hit
  obtain ⟨z, ⟨close, off⟩, projected⟩ := hit
  have away : z ∉ O := fun h => off (mem_iUnion.mpr ⟨0, by simpa only [geometricDeckOrbit_zero] using h⟩)
  have onTrace : z ∈ cutGeodesicTrace v 1 r := by
    rw [← closure_cutGeodesicSide_sdiff_eq_trace r dim i]
    exact ⟨close, away⟩
  have hitEdge : P z ∈ range ((cutEdgeCell v g W e).realization (by decide)) := by
    change P z = liftedEdgePoint v g e.property.1 t at projected
    rw [projected]
    exact ⟨graphEdgeParameter v g e.property.1 t, liftedEdgePoint_eq_realization v g e.property.1 t⟩
  obtain ⟨d, pointEq, cellEq⟩ := exists_cutEdgePoint_of_projected_trace_in_edge r
    (identityCosetToCoset g) (identityCosetToCoset_equivariant g) onTrace hitEdge
  exact ⟨d, by change cutEdgePoint r d ∉ U; rwa [pointEq], cellEq⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
