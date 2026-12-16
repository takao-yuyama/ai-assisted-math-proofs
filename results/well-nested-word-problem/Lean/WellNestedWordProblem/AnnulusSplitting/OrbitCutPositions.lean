import WellNestedWordProblem.AnnulusSplitting.DeckSidePullback
import WellNestedWordProblem.AnnulusSplitting.GeometricAlternation
import WellNestedWordProblem.AnnulusSplitting.TransverseDeckPositions
import WellNestedWordProblem.AnnulusSplitting.LocallyFiniteOrbit
import WNAlternatingClippedEndpoints

/-! Recognize the boundaries in an alternating deck orbit as
positioned cuts and control their contacts in a fixed face. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusOrbitCutPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
local notation "Cover" => CosetCover v (1 : G)

/-- A finite cyclic cut with positions on its regular lift. The
positions may vary while the vertex shore is kept fixed. -/
structure PositionedRegularCut (v : Voltage K G) (a : G) where
  shore : Set (V × Geometry.Schreier.Vertex a)
  finiteCut : FiniteCut (liftedGraph v a) shore
  positions : RegularCutEdge v a shore → EdgePosition

/-- Forget the local length minimality when reading the geometry of an axis. -/
def LocallyShortestAxis.positioned (A : LocallyShortestAxis v a) : PositionedRegularCut v a :=
  ⟨A.shore, A.finiteCut, A.positions⟩

namespace PositionedRegularCut

variable (A : PositionedRegularCut v a)

abbrev trace := cutGeodesicTrace v 1 A.positions

abbrev side (i : Bool) := cutGeodesicSide v 1 A.positions i

/-- The markers whose actual points lie in a given fragment. -/
abbrev fragmentCutEdges (F : Set Cover) : Set (RegularCutEdge v a A.shore) :=
  {e | cutEdgePoint A.positions e ∈ F}

abbrev geometricSideOrbit (g : G) (i : Bool) (n : ℤ) : Set Cover :=
  geometricDeckOrbit g (A.side i) n

theorem geometricSideOrbit_zero (g : G) (i : Bool) :
    A.geometricSideOrbit g i 0 = A.side i :=
  geometricDeckOrbit_zero g (A.side i)

theorem geometricSideOrbit_shift (g : G) (i : Bool) (n k : ℤ) (z : Cover) :
    v.mapTotalSheet (translateIdentity (g ^ k)) z ∈ A.geometricSideOrbit g i (n + k) ↔
      z ∈ A.geometricSideOrbit g i n :=
  geometricDeckOrbit_shift g (A.side i) n k z

theorem isOpen_geometricSideOrbit (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (n : ℤ) : IsOpen (A.geometricSideOrbit g i n) :=
  (isOpen_cutGeodesicSide v 1 A.positions dim i).preimage (continuous_mapTotalSheet_deck (g ^ n)⁻¹)

/-- Positions on the regular cut transported by the indicated power. -/
abbrev orbitCutPositions (g : G) (n : ℤ) :
    CutEdge v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore) → EdgePosition :=
  A.positions ∘ sheetCutEdgeEquiv v 1 (identityDeckSheet (g ^ n)⁻¹) (identityDeckSheet_action (g ^ n)⁻¹)

theorem cutGeodesicTrace_orbitCutPositions (g : G) (n : ℤ) :
    cutGeodesicTrace v 1 (A.orbitCutPositions g n) =
      v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' A.trace :=
  (cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet (g ^ n)⁻¹)
    (identityDeckSheet_action (g ^ n)⁻¹) A.positions).symm

theorem geometricSideOrbit_eq_geodesicSide (g : G) (i : Bool) (n : ℤ)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) :
    A.geometricSideOrbit g i n = cutGeodesicSide v 1 (A.orbitCutPositions g n) i :=
  cutGeodesicSide_deckPullback A.positions (g ^ n)⁻¹ dim i

theorem closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (n : ℤ) :
    closure (A.geometricSideOrbit g i n) \ A.geometricSideOrbit g i n =
      cutGeodesicTrace v 1 (A.orbitCutPositions g n) := by
  rw [A.geometricSideOrbit_eq_geodesicSide g i n dim]
  exact closure_cutGeodesicSide_sdiff_eq_trace (A.orbitCutPositions g n) dim i

theorem clippedShoreBoundary_zero_subset_trace (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) :
    clippedShoreBoundary (A.geometricSideOrbit g i) 0 ⊆ A.trace := by
  intro x hx
  have boundary := hx.1
  change x ∈ closure (A.geometricSideOrbit g i 0) \ A.geometricSideOrbit g i 0 at boundary
  rwa [A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim] at boundary

/-- Distinct coordinates of the periodic axis imply that a marked
point of any translated cut avoids both adjacent translates. -/
theorem orbitCutPoint_avoid_adjacent_traces {g : G}
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (n : ℤ)
    (e : CutEdge v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore)) :
    cutEdgePoint (A.orbitCutPositions g n) e ∉
      cutGeodesicTrace v 1 (A.orbitCutPositions g (n - 1)) ∪
      cutGeodesicTrace v 1 (A.orbitCutPositions g (n + 1)) := by
  let z := cutEdgePoint (A.orbitCutPositions g n) e
  let w := v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) z
  have onTrace : w ∈ A.trace := by
    have onOrbit := cutEdgePoint_mem_trace (A.orbitCutPositions g n) e
    rw [A.cutGeodesicTrace_orbitCutPositions] at onOrbit
    exact onOrbit
  have noHit (h : G) (outsideH : ∀ k : ℤ, a ^ k ≠ h)
      (hit : v.mapTotalSheet (translateIdentity h) w ∈ A.trace) : False := by
    have baseTrace : A.trace = cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) :=
      congrArg (cutGeodesicTrace v 1) positions
    rw [baseTrace] at onTrace hit
    obtain ⟨f, _, active⟩ :=
      (transverse_intersection_of_distinct_canonical_cut_positions p distinct h outsideH).1 w ⟨onTrace, hit⟩
    exact not_all_active_in_triangle_of_cutEdgePoint (A.orbitCutPositions g n) e (z := w) rfl f active
  rintro (before | after)
  · apply noHit g outside
    change (v.mapTotalSheet (translateIdentity g) ∘ v.mapTotalSheet (translateIdentity (g ^ n)⁻¹)) z ∈ A.trace
    rw [← mapTotalSheet_deck_mul,
      show g * (g ^ n)⁻¹ = (g ^ (n - 1))⁻¹ by rw [zpow_sub, zpow_one, mul_inv_rev, inv_inv]]
    rw [A.cutGeodesicTrace_orbitCutPositions] at before
    exact before
  · have notInv (k : ℤ) (eq : a ^ k = g⁻¹) : False := by
      apply outside (-k)
      rw [zpow_neg, eq, inv_inv]
    apply noHit g⁻¹ notInv
    change (v.mapTotalSheet (translateIdentity g⁻¹) ∘ v.mapTotalSheet (translateIdentity (g ^ n)⁻¹)) z ∈ A.trace
    rw [← mapTotalSheet_deck_mul,
      show g⁻¹ * (g ^ n)⁻¹ = (g ^ (n + 1))⁻¹ by rw [zpow_add, zpow_one, mul_inv_rev]]
    rw [A.cutGeodesicTrace_orbitCutPositions] at after
    exact after

/-- The two tracks which clip a single translated track are disjoint
by the two-step nesting of the geometric sides. -/
theorem disjoint_adjacent_orbitCutTraces (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ k, closure (A.geometricSideOrbit g i (k + 2)) ⊆ A.geometricSideOrbit g i k) (n : ℤ) :
    Disjoint (cutGeodesicTrace v 1 (A.orbitCutPositions g (n - 1)))
      (cutGeodesicTrace v 1 (A.orbitCutPositions g (n + 1))) := by
  rw [← A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim (n - 1),
    ← A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim (n + 1)]
  apply Set.disjoint_left.mpr
  intro x earlier later
  apply earlier.2
  have within := nested (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega] at within
  exact within later.1

end PositionedRegularCut

private theorem finite_vertices_active_on_compact (v : Voltage K G)
    {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    {u : V × Geometry.Schreier.Vertex (1 : G) | ∃ z ∈ C, activeVertex v 1 z u}.Finite := by
  let _ := graphLocallyFinite v (1 : G)
  obtain ⟨F, covers⟩ := finite_active_vertices v 1 compact
  apply (closedNeighborhood_finite (D := liftedGraph v (1 : G)) F.finite_toSet).subset
  rintro u ⟨z, hz, active⟩
  obtain ⟨w, hw, atW⟩ := covers z hz
  by_cases same : w.1 = u.1
  · exact (activeVertex_injective v 1 atW active same) ▸ mem_closedNeighborhood_of_mem hw
  · exact mem_closedNeighborhood_of_adj hw (activeVertex_adj v 1 atW active same)

/-- A compact clipped fragment has only finitely many deck translates
meeting another compact set. Every such power takes an active vertex
of the initial fragment to an active vertex of the test set. -/
theorem finite_clipped_geometricDeckOrbit_meeting_compact (g : G) (O : Set Cover)
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (origin : IsCompact (clippedShoreBoundary (geometricDeckOrbit g O) 0))
    {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    {n : ℤ | (clippedShoreBoundary (geometricDeckOrbit g O) n ∩ C).Nonempty}.Finite := by
  obtain ⟨F, covers⟩ := finite_active_vertices v 1 origin
  let W := {u : V × Geometry.Schreier.Vertex (1 : G) | ∃ z ∈ C, activeVertex v 1 z u}
  let key (pair : (V × Geometry.Schreier.Vertex (1 : G)) × (V × Geometry.Schreier.Vertex (1 : G))) :=
    pair.1.2.out * pair.2.2.out⁻¹
  apply (((finite_vertices_active_on_compact v compact).prod F.finite_toSet).image key
    |>.preimage live.injOn).subset
  intro n hn
  obtain ⟨z, onClip, onC⟩ := hn
  let move := regularDeckHomeomorph v (g ^ n)
  obtain ⟨x, rfl⟩ := move.surjective z
  have transport (j : ℤ) (x : Cover) : move x ∈ geometricDeckOrbit g O (j + n) ↔
      x ∈ geometricDeckOrbit g O j :=
    geometricDeckOrbit_shift g O j n x
  have onOrigin : x ∈ clippedShoreBoundary (geometricDeckOrbit g O) 0 := by
    apply (clippedShoreBoundary_move _ move transport 0 x).mp
    simpa only [zero_add] using onClip
  obtain ⟨w, hw, active⟩ := covers x onOrigin
  let y := translateVertex (g ^ n) w
  have activeY : activeVertex v 1 (move x) y := (activeVertex_map_deck_iff v (g ^ n) x w).mpr active
  refine ⟨(y, w), ⟨show y ∈ W from ⟨move x, onC, activeY⟩, hw⟩, ?_⟩
  change y.2.out * w.2.out⁻¹ = g ^ n
  rw [translated_vertex_out, mul_inv_cancel_right]

/-- Finiteness of the pieces visible in a closed face uses compactness
of the clipped piece and the infinite order of the deck direction. -/
theorem PositionedRegularCut.finite_clippedShoreBoundaries_in_face
    (A : PositionedRegularCut v a) (g : G) (i : Bool)
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (compact : IsCompact (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (f : CoverCell v 1 3) :
    {n : ℤ | (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide))).Nonempty}.Finite := by
  let _ : CompactSpace (simplex f.base.val) := isCompact_iff_compactSpace.mp (simplex_compact _)
  exact finite_clipped_geometricDeckOrbit_meeting_compact g (A.side i) live compact
    (isCompact_range (f.realization (by decide)).continuous)

section ShortestAxis

variable (A : LocallyShortestAxis v a)

abbrev LocallyShortestAxis.orbitCutPositions (g : G) (n : ℤ) :
    CutEdge v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore) → EdgePosition :=
  A.positioned.orbitCutPositions g n

theorem LocallyShortestAxis.cutGeodesicTrace_orbitCutPositions (g : G) (n : ℤ) :
    cutGeodesicTrace v 1 (A.orbitCutPositions g n) =
      v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' A.trace :=
  A.positioned.cutGeodesicTrace_orbitCutPositions g n

theorem LocallyShortestAxis.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (n : ℤ) :
    closure (A.geometricSideOrbit g i n) \ A.geometricSideOrbit g i n =
      cutGeodesicTrace v 1 (A.orbitCutPositions g n) :=
  A.positioned.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim n

theorem LocallyShortestAxis.orbitCutPoint_avoid_adjacent_traces {g : G}
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (n : ℤ)
    (e : CutEdge v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore)) :
    cutEdgePoint (A.orbitCutPositions g n) e ∉
      cutGeodesicTrace v 1 (A.orbitCutPositions g (n - 1)) ∪
      cutGeodesicTrace v 1 (A.orbitCutPositions g (n + 1)) :=
  A.positioned.orbitCutPoint_avoid_adjacent_traces positions distinct outside n e

theorem LocallyShortestAxis.disjoint_adjacent_orbitCutTraces (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ k, closure (A.geometricSideOrbit g i (k + 2)) ⊆ A.geometricSideOrbit g i k) (n : ℤ) :
    Disjoint (cutGeodesicTrace v 1 (A.orbitCutPositions g (n - 1)))
      (cutGeodesicTrace v 1 (A.orbitCutPositions g (n + 1))) :=
  A.positioned.disjoint_adjacent_orbitCutTraces g i dim nested n

/-- In a fixed triangular face only finitely many of the clipped
pieces of an orbit with disjoint pole pairs can occur. -/
theorem LocallyShortestAxis.finite_clippedShoreBoundaries_in_face {T : Type} {ev : T → G}
    {m : Marking ev} {g : G} (P : AxisPoles m a) (H : AxisPoles m g)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (f : CoverCell v 1 3) :
    {n : ℤ | (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide))).Nonempty}.Finite := by
  let _ : CompactSpace (simplex f.base.val) := isCompact_iff_compactSpace.mp (simplex_compact _)
  have compact := isCompact_range (f.realization (by decide)).continuous
  apply (finite_deck_powers_meeting_compact A P H δ hyp apart compact).subset
  rintro n ⟨z, clip, face⟩
  have boundary := clip.1
  rw [A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim n,
    A.cutGeodesicTrace_orbitCutPositions] at boundary
  exact ⟨z, face, boundary⟩

end ShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
