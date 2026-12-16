import WellNestedWordProblem.AnnulusSplitting.NormalizedLowerAlternation
import WellNestedWordProblem.AnnulusSplitting.PositionedReversingFragment
import WellNestedWordProblem.AnnulusSplitting.OneSidedFragmentLength

/-! Both pieces of a reversing strip support a one-sided pattern
after a common generic affine perturbation of the periodic cut. -/

namespace WellNestedWordProblem.Classification

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary
open scoped Topology

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedPerturbedPatterns {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "D" => liftedGraph v (1 : G)

private theorem clippedShoreBoundary_lower_eq_strip_fragment
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {S : Set (V × Schreier.Vertex a)}
    (q : CutEdge v a S → EdgePosition) (g : G) (s : Bool) :
    let h := a⁻¹ * g
    clippedShoreBoundary (fun n : ℤ => periodicCutSide q (h ^ n)⁻¹ (!s)) 0 =
      cutGeodesicTrace v 1 (q ∘ projectRegularCutEdge v a) ∩
        (closure (geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) s) 0) \ periodicCutSide q g s) := by
  let h := a⁻¹ * g
  have inverse : h⁻¹ = g⁻¹ * a := by dsimp [h]; group
  have prev : periodicCutSide q h (!s) = periodicCutSide q g (!s) := by
    simpa only [zpow_neg_one] using periodicCutSide_zpow_mul dim q (-1) g (!s)
  dsimp only [clippedShoreBoundary]
  rw [zero_sub, zero_add, zpow_zero, inv_one, periodicCutSide_one, closure_cutGeodesicSide_sdiff_eq_trace _ dim,
    zpow_neg_one, inv_inv, zpow_one, geometricDeckOrbit_zero]
  change _ ∩ (closure (periodicCutSide q h (!s)) \ periodicCutSide q h⁻¹ (!s)) = _
  rw [prev, inverse, closure_periodicCutSide_eq_compl_opposite dim q g (!s), Bool.not_not,
    closure_periodicCutSide_eq_compl_opposite dim q (g⁻¹ * a) s]
  ext z
  exact and_congr Iff.rfl and_comm

set_option maxHeartbeats 3000000 in
/-- For a good reversing crossing, the perturbed strip supports two
one-sided normal patterns. Their combined marker count is bounded by
the period weight, their containing fragments account for the entire
period length. -/
theorem eventually_affineCutPositions_oneSidedPatterns_on_normalized_reversing_fragments
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (velocity : CutEdge v a A.shore → ℝ) (injective : Function.Injective velocity) :
    let g := N.deck
    let h := a⁻¹ * g
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      let q := affineCutPositions p velocity t
      let r := q ∘ projectRegularCutEdge v a
      let O := geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) s) 0
      let I := geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) s) 1
      let M := periodicCutSide q g s
      let Z := cutGeodesicTrace v 1 r
      let lowerFragment := Z ∩ (closure O \ M)
      let upperFragment := Z ∩ (closure M \ I)
      ∃ (lower : PositionedOneSidedPatternOnFragment r h lowerFragment)
        (upper : PositionedOneSidedPatternOnFragment r g upperFragment),
        {e | cutEdgePoint r e ∈ lowerFragment}.ncard +
          {e | cutEdgePoint r e ∈ upperFragment}.ncard = (crossingEdges (liftedGraph v a) A.shore).ncard ∧
        lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v a) A.shore).ncard ∧
        projectedCutLength A.finiteCut q lowerFragment + projectedCutLength A.finiteCut q upperFragment =
          cutTotalLength v a A.finiteCut q := by
  let g := N.deck
  let h := a⁻¹ * g
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨upperNested, upperLast, upperCompact, upperInfinite, ⟨H⟩⟩ :=
    normalized_reversing_periodicCutSide_data tf ambient oneEnd dim δ hyp positions N
      reverse squareDisjoint previousDisjoint
  obtain ⟨lowerNested, lowerLast, lowerCompact, lowerInfinite, ⟨L⟩, lowerCommon⟩ :=
    normalized_reversing_lower_periodicCutSide_data tf ambient oneEnd dim δ hyp positions N
      reverse squareDisjoint previousDisjoint
  let _ : Infinite (V × Schreier.Vertex (g ^ 2)) := upperInfinite
  let _ : Infinite (V × Schreier.Vertex (h ^ 2)) := lowerInfinite
  obtain ⟨_, offInitial, offMiddle, _, _, _⟩ :=
    exists_pulledBack_period_strip_of_normalized_crossing tf ambient oneEnd dim δ hyp
      positions N squareDisjoint previousDisjoint
  obtain ⟨stripLast, inside, outside, corners⟩ :=
    eventually_affineCutPositions_normalized_reversing_clipped_corners tf ambient oneEnd dim δ hyp
      positions N reverse squareDisjoint previousDisjoint velocity injective
  have period := eventually_affineCutPositions_closedFragments_weight_length dim A.finiteCut
    p velocity injective (g⁻¹ * a) g s s offInitial offMiddle stripLast inside outside
  filter_upwards [eventually_affineCutPositions_preserve_deck_nesting dim A.finiteCut p velocity injective,
    period, corners] with t moveData periodData cornerData
  let q := affineCutPositions p velocity t
  let r := q ∘ projectRegularCutEdge v a
  let O := geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) s) 0
  let I := geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) s) 1
  let M := periodicCutSide q g s
  let Z := cutGeodesicTrace v 1 r
  let low := Z ∩ (closure O \ M)
  let high := Z ∩ (closure M \ I)
  obtain ⟨_, preserves⟩ := moveData
  obtain ⟨_, _, _, _, count, length⟩ := periodData
  obtain ⟨_, upperId, _⟩ := cornerData
  obtain ⟨_, ⟨oldLower⟩⟩ := nonempty_positioned_oneSidedPatternOnFragment_of_preserved_nesting
    base loops oneEnd dim noThree A.finiteCut L (!s) lowerCommon preserves lowerNested lowerLast lowerCompact
  obtain ⟨_, ⟨oldUpper⟩⟩ := nonempty_positioned_oneSidedPatternOnFragment_of_preserved_nesting
    base loops oneEnd dim noThree A.finiteCut H s N.trivial_common_period preserves upperNested upperLast upperCompact
  have lowerId : clippedShoreBoundary (fun n : ℤ => periodicCutSide q (h ^ n)⁻¹ (!s)) 0 = low :=
    clippedShoreBoundary_lower_eq_strip_fragment dim q g s
  have lower : PositionedOneSidedPatternOnFragment r h low := by
    rw [← lowerId]
    exact oldLower
  have upper : PositionedOneSidedPatternOnFragment r g high := by
    change clippedShoreBoundary (fun n : ℤ => periodicCutSide q (g ^ n)⁻¹ s) 0 = high at upperId
    rw [← upperId]
    exact oldUpper
  have onTrace (W : Set (CosetCover v (1 : G))) :
      {e | cutEdgePoint r e ∈ Z ∩ W} = {e | cutEdgePoint r e ∈ W} := by
    ext e
    exact and_iff_right (cutEdgePoint_mem_trace r e)
  have fullCount : {e | cutEdgePoint r e ∈ low}.ncard + {e | cutEdgePoint r e ∈ high}.ncard =
      (crossingEdges (liftedGraph v a) A.shore).ncard := by
    change {e | cutEdgePoint r e ∈ Z ∩ _}.ncard + {e | cutEdgePoint r e ∈ Z ∩ _}.ncard = _
    rw [onTrace, onTrace]
    exact count
  exact ⟨lower, upper, fullCount, (Nat.add_le_add lower.weight_le upper.weight_le).trans_eq fullCount, length⟩

set_option maxHeartbeats 5500000 in
/-- At the full period weight, a transverse joint of the upper
alternating boundary contributes its quantitative saving to the sum
of the two perturbed replacement lengths. -/
theorem eventually_affineCutPositions_normalized_reversing_length_with_corner_saving
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (velocity : CutEdge v a A.shore → ℝ) (injective : Function.Injective velocity) :
    let g := N.deck
    let h := a⁻¹ * g
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      let q := affineCutPositions p velocity t
      let B : PositionedRegularCut v a := ⟨A.shore, A.finiteCut, q ∘ projectRegularCutEdge v a⟩
      let low := clippedShoreBoundary (B.geometricSideOrbit h (!s)) 0
      let high := clippedShoreBoundary (B.geometricSideOrbit g s) 0
      let weight := (crossingEdges (liftedGraph v a) A.shore).ncard
      let periodLength := cutTotalLength v a A.finiteCut q
      ∀ f : CoverCell v 1 3,
        ∃ (lower : PositionedOneSidedPatternOnFragment B.positions h low)
          (upper : PositionedOneSidedPatternOnFragment B.positions g high),
          lower.weight + upper.weight ≤ weight ∧
          (lower.weight + upper.weight = weight → ∃ (pLower : Fin lower.weight → EdgePosition)
            (pUpper : Fin upper.weight → EdgePosition),
            lower.hyperbolicLength pLower + upper.hyperbolicLength pUpper ≤ periodLength ∧
            ∀ (n m : ℤ) (z : CosetCover v (1 : G)), n ≠ m →
              cutFaceChordsCross v 1 (B.orbitCutPositions g n) (B.orbitCutPositions g m) f →
              z ∈ clippedShoreBoundary (B.geometricSideOrbit g s) n →
              z ∈ clippedShoreBoundary (B.geometricSideOrbit g s) m →
              z ∈ range (f.realization (by decide)) →
              ∃ (left : ClippedOrbitFaceArc B g s n f) (right : ClippedOrbitFaceArc B g s m f) (r u : Bool),
                left.endpoint r = z ∧ right.endpoint u = z ∧ 0 < left.cornerSaving right r u ∧
                lower.hyperbolicLength pLower + upper.hyperbolicLength pUpper + left.cornerSaving right r u ≤
                  periodLength) := by
  let g := N.deck
  let h := a⁻¹ * g
  let b := g⁻¹ * a
  let U := regularCutSide v a A.shore
  let E : CutEdge v 1 (translateVertex b ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet b) (identityDeckSheet_action b)
  let π := v.mapTotalSheet (identityCosetToCoset a)
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨oldUpperNested, oldUpperLast, _, _, ⟨H⟩⟩ :=
    normalized_reversing_periodicCutSide_data tf ambient oneEnd dim δ hyp positions N
      reverse squareDisjoint previousDisjoint
  obtain ⟨oldLowerNested, oldLowerLast, _, _, ⟨L⟩, _⟩ :=
    normalized_reversing_lower_periodicCutSide_data tf ambient oneEnd dim δ hyp positions N
      reverse squareDisjoint previousDisjoint
  obtain ⟨_, offInitial, offMiddle, _, _, _⟩ :=
    exists_pulledBack_period_strip_of_normalized_crossing tf ambient oneEnd dim δ hyp
      positions N squareDisjoint previousDisjoint
  have offLower (k : ℤ) (equal : a ^ k = h) : False := by
    apply offMiddle (1 + k)
    rw [zpow_add, zpow_one, equal]
    change a * (a⁻¹ * g) = g
    rw [mul_inv_cancel_left]
  obtain ⟨stripLast, inside, outside, corners⟩ :=
    eventually_affineCutPositions_normalized_reversing_clipped_corners tf ambient oneEnd dim δ hyp
      positions N reverse squareDisjoint previousDisjoint velocity injective
  have period := eventually_affineCutPositions_closedFragments_weight_length dim A.finiteCut
    p velocity injective b g s s offInitial offMiddle stripLast inside outside
  have patterns := eventually_affineCutPositions_oneSidedPatterns_on_normalized_reversing_fragments tf
    base loops oneEnd dim δ hyp noThree positions N reverse squareDisjoint previousDisjoint velocity injective
  filter_upwards [eventually_affineCutPositions_preserve_deck_nesting dim A.finiteCut p velocity injective,
    period, corners, patterns] with t moveData periodData cornerData patternData
  dsimp only
  intro f
  let q := affineCutPositions p velocity t
  let r := q ∘ projectRegularCutEdge v a
  let B : PositionedRegularCut v a := ⟨A.shore, A.finiteCut, r⟩
  let O₀ := periodicCutSide q b s
  let O := geometricDeckOrbit a O₀ 0
  let I := geometricDeckOrbit a O₀ 1
  let M := periodicCutSide q g s
  let low := clippedShoreBoundary (B.geometricSideOrbit h (!s)) 0
  let high := clippedShoreBoundary (B.geometricSideOrbit g s) 0
  let weight := (crossingEdges (liftedGraph v a) A.shore).ncard
  obtain ⟨distinct, preserves⟩ := moveData
  obtain ⟨_, inner, outer, last, _, _⟩ := periodData
  obtain ⟨_, upperId, _⟩ := cornerData
  have lowerId : low = B.trace ∩ (closure O \ M) :=
    clippedShoreBoundary_lower_eq_strip_fragment dim q g s
  have highId : high = B.trace ∩ (closure M \ I) := upperId
  change ∃ (lower : PositionedOneSidedPatternOnFragment r h (B.trace ∩ (closure O \ M)))
    (upper : PositionedOneSidedPatternOnFragment r g (B.trace ∩ (closure M \ I))),
    (B.fragmentCutEdges (B.trace ∩ (closure O \ M))).ncard +
      (B.fragmentCutEdges (B.trace ∩ (closure M \ I))).ncard = weight ∧
    lower.weight + upper.weight ≤ weight ∧
    projectedCutLength A.finiteCut q (B.trace ∩ (closure O \ M)) +
      projectedCutLength A.finiteCut q (B.trace ∩ (closure M \ I)) = cutTotalLength v a A.finiteCut q at patternData
  rw [← lowerId, ← highId] at patternData
  obtain ⟨lower, upper, fullCount, weightBound, lengthSum⟩ := patternData
  refine ⟨lower, upper, weightBound, ?_⟩
  intro atWeight
  have lowWeight : lower.weight = (B.fragmentCutEdges low).ncard := by
    have first : lower.weight ≤ (B.fragmentCutEdges low).ncard := lower.weight_le
    have second : upper.weight ≤ (B.fragmentCutEdges high).ncard := upper.weight_le
    omega
  have highWeight : upper.weight = (B.fragmentCutEdges high).ncard := by
    have first : lower.weight ≤ (B.fragmentCutEdges low).ncard := lower.weight_le
    have second : upper.weight ≤ (B.fragmentCutEdges high).ncard := upper.weight_le
    omega
  let boundary := closure O \ O
  have initial : boundary = cutGeodesicTrace v 1 (r ∘ E) := by
    have placed : O₀ = cutGeodesicSide v 1 (r ∘ E) s := cutGeodesicSide_deckPullback r b dim s
    change closure (geometricDeckOrbit a O₀ 0) \ geometricDeckOrbit a O₀ 0 = _
    rw [geometricDeckOrbit_zero, placed, closure_cutGeodesicSide_sdiff_eq_trace _ dim]
  have missInitial (e : RegularCutEdge v a A.shore) :
      cutEdgePoint r e ∉ cutGeodesicTrace v 1 (r ∘ E) := by
    have pulled : v.mapTotalSheet (translateIdentity b) ⁻¹' B.trace = cutGeodesicTrace v 1 (r ∘ E) :=
      cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet b) (identityDeckSheet_action b) r
    rw [← pulled]
    exact (transverse_intersection_of_distinct_canonical_cut_positions q distinct b offInitial).2 e
  obtain ⟨injLow, injHigh, null⟩ := project_geometricDeckOrbit_fragments_injOn_off_initial_boundary
    O₀ q M last (subset_closure.trans inner) (subset_closure.trans outer) (r ∘ E) initial missInitial
  have forgetTrace (W : Set (CosetCover v (1 : G))) : ((B.trace ∩ W) \ boundary) ⊆ W \ boundary :=
    fun _ hz => ⟨hz.1.2, hz.2⟩
  have lowInj : Set.InjOn π (low \ boundary) := by
    rw [lowerId]
    exact injLow.mono (forgetTrace (closure O \ M))
  have highInj : Set.InjOn π (high \ boundary) := by
    rw [highId]
    exact injHigh.mono (forgetTrace (closure M \ I))
  obtain ⟨lowNested, lowLast⟩ := periodicCutSide_alternating_thresholds_of_preserved_nesting
    dim h (!s) preserves oldLowerNested oldLowerLast
  obtain ⟨highNested, highLast⟩ := periodicCutSide_alternating_thresholds_of_preserved_nesting
    dim g s preserves oldUpperNested oldUpperLast
  obtain ⟨pLower, lowLength, _⟩ := lower.exists_length_bounds_with_corner_saving (B := B) (p := q) (g := h) (i := !s)
    lowWeight rfl distinct offLower dim L.live
    (B.finite_clippedShoreBoundaries_in_face h (!s) L.live lower.compact)
    lowNested lowLast boundary lowInj null none
  obtain ⟨pUpper, highLength, saved⟩ := upper.exists_length_bounds_with_corner_saving (B := B) (p := q) (g := g) (i := s)
    highWeight rfl distinct offMiddle dim H.live
    (B.finite_clippedShoreBoundaries_in_face g s H.live upper.compact)
    highNested highLast boundary highInj null (some f)
  refine ⟨pLower, pUpper, (add_le_add lowLength highLength).trans lengthSum.le, ?_⟩
  intro n m z different cross onLeft onRight onFace
  obtain ⟨left, right, r, u, first, second, positive, highShort⟩ :=
    saved f rfl n m z different cross onLeft onRight onFace
  refine ⟨left, right, r, u, first, second, positive, ?_⟩
  rw [add_assoc]
  exact (add_le_add lowLength highShort).trans lengthSum.le


end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.eventually_affineCutPositions_oneSidedPatterns_on_normalized_reversing_fragments

#print axioms WellNestedWordProblem.Classification.eventually_affineCutPositions_normalized_reversing_length_with_corner_saving
