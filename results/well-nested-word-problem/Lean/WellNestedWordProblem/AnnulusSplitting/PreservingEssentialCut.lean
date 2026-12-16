import WellNestedWordProblem.AnnulusSplitting.PeriodicLabels
import WellNestedWordProblem.AnnulusSplitting.PreservingClosedOrbit
import WellNestedWordProblem.AnnulusSplitting.PreservingPeriodicEnds
import WellNestedWordProblem.AnnulusSplitting.PreservingSideInfinity

/-! The projected open side of a preserving crossing gives an
essential cut in the cyclic cover. Both vertex sides are infinite. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation MullerSchupp.CenterGeometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingEssentialCut {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)
local notation "O" => Geometry.wordDistance m

/-- The vertex shore descended from the open geometric orbit. -/
abbrev LocallyShortestAxis.preservingVertexSide {a : G} (A : LocallyShortestAxis v a) (g : G) (i : Bool) :
    Set (V × Geometry.Schreier.Vertex g) :=
  (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹'
    (v.mapTotalSheet (identityCosetToCoset g) '' ⋃ n, A.geometricSideOrbit g i n)

set_option maxHeartbeats 2300000 in
/-- A ray outside the ideal boundaries of all open translates and off
the two poles remains on the complementary side at large depths.
Its image in the cyclic cover gives infinitely many vertices. -/
theorem LocallyShortestAxis.preserving_vertexSide_compl_infinite_of_boundary_point
    {a g : G} (A : LocallyShortestAxis v a) (H : AxisPoles m g)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint O δ)
    (u : V) (i : Bool) (offPositive : H.positive ∉ A.idealSide m i) (offNegative : H.negative ∉ A.idealSide m i)
    {x : X} (offH : x ∉ H.points) (outside : ∀ n : ℤ, x ∉ boundaryAction m δ hyp (g ^ n) '' A.idealSide m i) :
    (A.preservingVertexSide g i)ᶜ.Infinite := by
  let W := A.preservingVertexSide g i
  let E := (fun y : V × Geometry.Schreier.Vertex (1 : G) => y.2.out) '' A.vertexSide i
  have accum : boundaryAccumulationOfLabels m E = A.idealSide m i :=
    (regionIdealBoundary_side_eq_labelBoundary v m A.positions dim i).symm
  have offEach (n : ℤ) : x ∉ boundaryAccumulationOfLabels m ((g ^ n * ·) '' E) := by
    rw [← boundaryAccumulationOfLabels_translate m δ hyp, accum]
    exact outside n
  obtain ⟨R, notLabels⟩ := eventually_outside_periodic_labels δ hyp H
    (accum.symm ▸ offPositive) (accum.symm ▸ offNegative) offH offEach
  have onOrbit (y : V × Geometry.Schreier.Vertex (1 : G)) (on : identityGraphToCoset v g y ∈ W) :
      y.2.out ∈ ⋃ n : ℤ, ((g ^ n * ·) '' E) := by
    let π := v.mapTotalSheet (identityCosetToCoset g)
    let z := (fiberAtVertex v 1 y.1 y.2).val
    have hit : z ∈ π ⁻¹' (π '' ⋃ n, A.geometricSideOrbit g i n) := on
    have lift : π ⁻¹' (π '' ⋃ n, A.geometricSideOrbit g i n) = ⋃ n, A.geometricSideOrbit g i n :=
      preimage_image_union_geometricDeckOrbit g (A.side i)
    rw [lift] at hit
    obtain ⟨n, hn⟩ := mem_iUnion.mp hit
    let b := (g ^ n)⁻¹
    let w := translateVertex b y
    have inside : (fiberAtVertex v 1 w.1 w.2).val ∈ A.side i := hn
    have vertex := (vertex_mem_cutGeodesicSide_iff v 1 A.positions i w).mp inside
    refine mem_iUnion.mpr ⟨n, w.2.out, ⟨w, vertex, rfl⟩, ?_⟩
    change g ^ n * (translateVertex b y).2.out = y.2.out
    rw [translated_vertex_out]
    exact mul_inv_cancel_left _ _
  change ¬ Wᶜ.Finite
  intro finite
  let S := (identityGraphToCoset v g) ⁻¹' Wᶜ
  have projectedFinite : ((identityGraphToCoset v g) '' S).Finite := finite.subset (image_preimage_subset _ _)
  have tracking : ∃ B : ℕ, ∀ j : ℕ, ∃ y ∈ S, (O).d ((repr x).pt j) y.2.out ≤ B := by
    refine ⟨R, fun j => ?_⟩
    let y : V × Geometry.Schreier.Vertex (1 : G) := (u, Geometry.Schreier.vertex 1 ((repr x).pt (j + R)))
    have label : y.2.out = (repr x).pt (j + R) := identityCoset_injective (Quotient.out_eq y.2)
    refine ⟨y, ?_, ?_⟩
    · exact fun on => notLabels (j + R) (by omega) (label ▸ onOrbit y on)
    · rw [label, (repr x).iso j (j + R) (by omega)]
      omega
  have atPole := mem_cyclic_limitSet_of_tracking_finite_projected_vertices projectedFinite tracking
  rw [H.limit_eq δ hyp] at atPole
  exact offH atPole

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingEssentialCut {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

set_option maxHeartbeats 3500000 in
/-- The small open orbit in the preserving crossing gives a finite cut
of the associated cyclic cover. Its weight is bounded by the number
of markers on the retained part of the reference trace. -/
theorem preserving_finiteCut_of_crossing
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s))
    (r : Bool) (positiveSquare : boundaryAction m δ hyp (g ^ 2) P.positive ∈ A.idealSide m r) :
    let W := A.preservingVertexSide g (!r)
    let marks := {e : RegularCutEdge v a A.shore |
      cutEdgePoint A.positions e ∈ preservingShoreFragment (A.geometricSideOrbit g (!r)) 0}
    FiniteCut (liftedGraph v g) W ∧ (crossingEdges (liftedGraph v g) W).ncard ≤ marks.ncard := by
  let W := A.preservingVertexSide g (!r)
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  have apartPH := P.disjoint_of_disjoint_translate H δ hyp apart
  obtain ⟨⟨positive, negative⟩, closedApart⟩ :=
    A.preserving_closedSideOrbit one base loops dim δ hyp P H apart meet square s forward backward r positiveSquare
  have later := A.disjoint_later_translates_of_preserving_crossing one base loops dim δ hyp
    P H apart meet square s forward backward
  obtain ⟨B, leftEq, _⟩ := preserving_boundarySides_of_disjoint_later_translates
    one base loops dim δ hyp A P H apart meet later s forward backward r positive negative
  obtain ⟨x, hx⟩ := B.rightNonempty
  have offH : x ∉ H.points := by
    change x ∈ ({H.positive, H.negative} : Set _)ᶜ
    rw [← B.cover]
    exact Or.inr hx
  have outside (n : ℤ) : x ∉ boundaryAction m δ hyp (g ^ n) '' A.idealSide m (!r) :=
    fun on => Set.disjoint_left.mp B.disjoint (leftEq.symm ▸ mem_iUnion.mpr ⟨n, on⟩) hx
  have joined := A.idealSide_properties P ambient dim δ hyp r
  have offPositive : H.positive ∉ A.idealSide m (!r) :=
    fun on => Set.disjoint_left.mp apartPH (joined.2.2 ▸ ⟨positive, on⟩) (mem_insert _ _)
  have offNegative : H.negative ∉ A.idealSide m (!r) :=
    fun on => Set.disjoint_left.mp apartPH (joined.2.2 ▸ ⟨negative, on⟩) (mem_insert_of_mem _ (mem_singleton _))
  have left : W.Infinite := A.preserving_vertexSide_infinite P H ambient dim δ hyp apartPH (!r)
  have right : Wᶜ.Infinite :=
    A.preserving_vertexSide_compl_infinite_of_boundary_point H dim δ hyp u (!r) offPositive offNegative offH outside
  have finiteSides := A.locallyFinite_small_geometricSideOrbit P H ambient dim δ hyp apartPH r positive negative
  have small := A.isCompact_preservingShoreFragment P ambient oneEnd dim δ hyp apart meet s forward backward (!r)
  obtain ⟨frontier, _, weight⟩ := A.preserving_vertexSide_marker_bound g (!r) dim finiteSides closedApart small
  exact ⟨⟨left, right, frontier⟩, weight⟩

set_option maxHeartbeats 2750000 in
/-- Both periods of a normalized preserving crossing give essential
vertex cuts in their own cyclic covers. -/
theorem normalized_preserving_finite_cuts
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s) (preserving : P.positive ∈ N.middle.idealSide m (!s))
    (square : Disjoint A.trace N.squareTrace) (previous : Disjoint A.trace N.previousTrace)
    (H : AxisPoles m N.deck) (J : AxisPoles m (N.deck * a⁻¹)) :
    let g := N.deck
    let k := g * a⁻¹
    FiniteCut (liftedGraph v g) (A.preservingVertexSide g (!s)) ∧
      FiniteCut (liftedGraph v k) (A.preservingVertexSide k s) := by
  have apart : Disjoint P.points (boundaryAction m δ hyp N.deck '' P.points) :=
    P.translatedBy_points δ hyp N.deck ▸ N.apart
  obtain ⟨apartK, meetK, squareK, forwardK, backwardK, endK⟩ :=
    preserving_previous_crossing_data dim positions N preserving previous
  exact ⟨(preserving_finiteCut_of_crossing one base loops dim δ hyp A P H apart
      (N.trace_eq ▸ N.meets) square s N.forward (N.backward_of_middle_side preserving) s N.square_positive).1,
    by simpa only [Bool.not_not] using
      (preserving_finiteCut_of_crossing one base loops dim δ hyp A P J apartK
        meetK squareK s forwardK backwardK (!s) endK).1⟩

end

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.preserving_vertexSide_compl_infinite_of_boundary_point
#print axioms WellNestedWordProblem.Classification.preserving_finiteCut_of_crossing
#print axioms WellNestedWordProblem.Classification.normalized_preserving_finite_cuts
