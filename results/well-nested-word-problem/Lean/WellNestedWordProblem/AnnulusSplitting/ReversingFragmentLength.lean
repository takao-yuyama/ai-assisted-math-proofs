import WellNestedWordProblem.AnnulusSplitting.ClosedFragmentLength
import WellNestedWordProblem.AnnulusSplitting.PeriodicCutPositions
import WellNestedWordProblem.AnnulusSplitting.ReversingTransverseWeight
import WellNestedWordProblem.AnnulusSplitting.ConjugateCutPositions
import WellNestedWordProblem.AnnulusSplitting.OneSidedFragmentLength

/-! The two compact fragments giving the one-sided patterns also
account for the length of the same normalized period. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingFragmentLength {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "D" => liftedGraph v (1 : G)

set_option maxHeartbeats 5500000 in
/-- The two closed fragments underlying the one-sided patterns in a
good reversing crossing have exactly one period's weight and length
when the fixed coordinates of the reference cut are distinct.
If the replacement patterns use the full period weight, the sum of
their lengths is strictly smaller than the original period length. -/
theorem exists_oneSidedPatterns_with_period_length_comparison_in_good_reversing_crossing
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let k := g * a⁻¹
    let b := MulAut.conj g a
    let d := MulAut.conj (k * g) a
    let B := N.middle
    ∃ (pB : CutEdge v b B.shore → EdgePosition)
      (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool)
      (lower : OneSidedPatternOnFragment B k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (upper : OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side s) \ C.side i))),
      B.positions = pB ∘ projectRegularCutEdge v b ∧ F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard +
        (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard =
          (crossingEdges (liftedGraph v b) B.shore).ncard ∧
      lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v b) B.shore).ncard ∧
      projectedCutLength B.finiteCut pB (B.trace ∩ (closure (F.side i) \ A.side s)) +
        projectedCutLength B.finiteCut pB (B.trace ∩ (closure (A.side s) \ C.side i)) =
          cutTotalLength v b B.finiteCut pB ∧
      (lower.weight + upper.weight = (crossingEdges (liftedGraph v b) B.shore).ncard →
        ∃ (qLower : Fin lower.weight → EdgePosition) (qUpper : Fin upper.weight → EdgePosition),
          lower.hyperbolicLength qLower + upper.hyperbolicLength qUpper <
            cutTotalLength v b B.finiteCut pB) := by
  let g := N.deck
  let b := MulAut.conj g a
  let B := N.middle
  obtain ⟨F, C, i, lower, upper, lowerOrbit, upperOrbit, previous, square, side, inner, outer, last, count, bound⟩ :=
    exists_oneSidedPatterns_and_orbits_and_period_in_good_reversing_crossing tf base loops oneEnd dim δ hyp noThree
      positions N reverse squareDisjoint previousDisjoint
  have stable := A.period_invariant_of_deck_translate B positions N.trace_eq
  obtain ⟨pB, positionsB⟩ := exists_cutPositions_of_periodic_trace B.positions stable
  have avoids := normalized_crossing_cutPoints_avoid_boundaries dim δ hyp positions distinct N previousDisjoint
  have initial : B.fragmentCutEdges F.trace = ∅ := by
    rw [previous]
    exact eq_empty_iff_forall_notMem.mpr fun e => (avoids e).2
  have middle : B.fragmentCutEdges A.trace = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun e => (avoids e).1
  rw [initial, middle, ncard_empty, add_zero, add_zero] at count bound
  have start : F.geometricSideOrbit b i 0 = F.side i := F.geometricSideOrbit_zero b i
  have up : F.geometricSideOrbit b i 1 ⊆ A.side s := by
    rw [← side]
    exact subset_closure.trans inner
  have down : A.side s ⊆ F.geometricSideOrbit b i 0 := by
    rw [start]
    exact subset_closure.trans outer
  have firstBoundary : closure (F.geometricSideOrbit b i 0) \ F.geometricSideOrbit b i 0 = F.trace := by
    rw [start]
    exact closure_cutGeodesicSide_sdiff_eq_trace F.positions dim i
  have midBoundary : closure (A.side s) \ A.side s = A.trace :=
    closure_cutGeodesicSide_sdiff_eq_trace A.positions dim s
  have missStart (e : RegularCutEdge v b B.shore) :
      cutEdgePoint (pB ∘ projectRegularCutEdge v b) e ∉ F.trace := by
    rw [← positionsB, previous]
    exact (avoids e).2
  have missMiddle (e : RegularCutEdge v b B.shore) :
      cutEdgePoint (pB ∘ projectRegularCutEdge v b) e ∉ A.trace := by
    rw [← positionsB]
    exact (avoids e).1
  have length := F.projectedCutLength_add_closed_fragments B.finiteCut pB i (A.side s)
    (isOpen_cutGeodesicSide v 1 A.positions dim s) dim last up down
    F.positions A.positions firstBoundary midBoundary missStart missMiddle
  change projectedCutLength B.finiteCut pB
      (cutGeodesicTrace v 1 (pB ∘ projectRegularCutEdge v b) ∩ (closure (F.geometricSideOrbit b i 0) \ A.side s)) +
        projectedCutLength B.finiteCut pB
      (cutGeodesicTrace v 1 (pB ∘ projectRegularCutEdge v b) ∩ (closure (A.side s) \ F.geometricSideOrbit b i 1)) =
      cutTotalLength v b B.finiteCut pB at length
  rw [← positionsB, start, ← side] at length
  refine ⟨pB, F, C, i, lower, upper, positionsB, previous, square, count, bound, length, ?_⟩
  intro sameWeight
  let nLow := (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard
  let nHigh := (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard
  have lowBound : lower.weight ≤ nLow := lower.weight_le
  have highBound : upper.weight ≤ nHigh := upper.weight_le
  have both : lower.weight + upper.weight = nLow + nHigh := sameWeight.trans count.symm
  have lowWeight : lower.weight = nLow :=
    le_antisymm lowBound (Nat.le_of_add_le_add_right (both.symm.le.trans (Nat.add_le_add_left highBound _)))
  have highWeight : upper.weight = nHigh :=
    le_antisymm highBound (Nat.le_of_add_le_add_left (both.symm.le.trans (Nat.add_le_add_right lowBound _)))
  have distinctB := A.distinct_cutCoordinates_of_deck_translate B positions positionsB N.trace_eq distinct
  obtain ⟨lowerInj, upperInj, null⟩ := F.project_geometric_period_fragments_injOn_off_initial_boundary
    pB i (A.side s) last up down F.positions firstBoundary missStart
  rw [start] at lowerInj null
  rw [start, ← side] at upperInj
  let E := closure (F.side i) \ F.side i
  have injLow : Set.InjOn (v.mapTotalSheet (identityCosetToCoset b))
      ((B.trace ∩ (closure (F.side i) \ A.side s)) \ E) :=
    lowerInj.mono (by
      intro x h
      exact ⟨h.1.2, h.2⟩)
  have injHigh : Set.InjOn (v.mapTotalSheet (identityCosetToCoset b))
      ((B.trace ∩ (closure (A.side s) \ C.side i)) \ E) :=
    upperInj.mono (by
      intro x h
      exact ⟨h.1.2, h.2⟩)
  obtain ⟨qLow, lowLength, _⟩ := lower.exists_length_bounds_of_weight_eq lowerOrbit.fragment.symm
    lowWeight positionsB distinctB lowerOrbit.outside dim N.poles lowerOrbit.poles δ hyp lowerOrbit.apart
    lowerOrbit.nested lowerOrbit.thresholds E injLow null
  obtain ⟨qHigh, _, shortHigh⟩ := upper.exists_length_bounds_of_weight_eq upperOrbit.fragment.symm
    highWeight positionsB distinctB upperOrbit.outside dim N.poles upperOrbit.poles δ hyp upperOrbit.apart
    upperOrbit.nested upperOrbit.thresholds E injHigh null
  have upperCorner := B.exists_transverseClippedCorner_of_crossing g upperOrbit.sign positionsB distinctB
    upperOrbit.outside dim upperOrbit.square upperOrbit.thresholds upperOrbit.meetsFirst
  exact ⟨qLow, qHigh, (add_lt_add_of_le_of_lt lowLength (shortHigh upperCorner)).trans_eq length⟩

/-- The two fragments in a good reversing crossing account for exactly
one period in the original cyclic cover. -/
theorem exists_oneSidedPatterns_with_period_length_in_good_reversing_crossing
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let k := g * a⁻¹
    let b := MulAut.conj g a
    let d := MulAut.conj (k * g) a
    let B := N.middle
    ∃ (pB : CutEdge v b B.shore → EdgePosition)
      (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool)
      (lower : OneSidedPatternOnFragment B k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (upper : OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side s) \ C.side i))),
      B.positions = pB ∘ projectRegularCutEdge v b ∧ F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard +
        (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard =
          (crossingEdges (liftedGraph v b) B.shore).ncard ∧
      lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v b) B.shore).ncard ∧
      projectedCutLength B.finiteCut pB (B.trace ∩ (closure (F.side i) \ A.side s)) +
        projectedCutLength B.finiteCut pB (B.trace ∩ (closure (A.side s) \ C.side i)) =
          cutTotalLength v b B.finiteCut pB := by
  obtain ⟨pB, F, C, i, lower, upper, positionsB, previous, square, count, bound, length, _⟩ :=
    exists_oneSidedPatterns_with_period_length_comparison_in_good_reversing_crossing tf base loops oneEnd dim
      δ hyp noThree positions distinct N reverse squareDisjoint previousDisjoint
  exact ⟨pB, F, C, i, lower, upper, positionsB, previous, square, count, bound, length⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_oneSidedPatterns_with_period_length_in_good_reversing_crossing
