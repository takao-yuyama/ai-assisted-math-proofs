import WellNestedWordProblem.AnnulusSplitting.CrossingFragmentGeometry
import WellNestedWordProblem.AnnulusSplitting.ReversingAdjacentTrack
import WellNestedWordProblem.AnnulusSplitting.GeometricFragmentWeight

/-! Two reversing fragments of a normalized crossing carry one-sided
patterns, and their cut-point counts account for a common period. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingFragmentPair {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "D" => liftedGraph v (1 : G)

set_option maxHeartbeats 2600000 in
/-- In a good reversing crossing, the two cyclic covers carry
one-sided patterns supported by complementary fragments of the
middle trace. Their combined cut-point count is the period weight
plus the cut-point counts on the initial and intermediate boundaries.
This bounds their total weight and retains the fundamental strip of the same fragments. -/
theorem exists_oneSidedPatterns_and_orbits_and_period_in_good_reversing_crossing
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
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let k := g * a⁻¹
    let b := MulAut.conj g a
    let d := MulAut.conj (k * g) a
    let B := N.middle
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool)
      (lower : OneSidedPatternOnFragment B k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (upper : OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side s) \ C.side i)))
      (_lowerOrbit : ReversingFragmentOrbit B N.poles k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (_upperOrbit : ReversingFragmentOrbit B N.poles g (B.trace ∩ (closure (A.side s) \ C.side i))),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      C.side i = F.geometricSideOrbit b i 1 ∧
      closure (C.side i) ⊆ A.side s ∧ closure (A.side s) ⊆ F.side i ∧
      (∀ z : CosetCover v (1 : G), ∃ last : ℤ, ∀ n, z ∈ F.geometricSideOrbit b i n ↔ n ≤ last) ∧
      (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard +
        (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard =
          (crossingEdges (liftedGraph v b) B.shore).ncard +
            (B.fragmentCutEdges F.trace).ncard + (B.fragmentCutEdges A.trace).ncard ∧
      lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v b) B.shore).ncard +
        (B.fragmentCutEdges F.trace).ncard + (B.fragmentCutEdges A.trace).ncard := by
  let α := boundaryAction m δ hyp
  let g := N.deck
  let k := g * a⁻¹
  let b := MulAut.conj g a
  let B := N.middle
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨F, C, i, prev, square, side, inside, outside, last, compact⟩ :=
    good_crossing_closure_side_chain_and_period tf ambient oneEnd dim δ hyp positions N squareDisjoint previousDisjoint
  obtain ⟨_, squareK, middleK, sidesK, polesK⟩ :=
    normalized_crossing_previous_transport dim δ hyp positions N
  have movePolesG : α g '' P.points = N.poles.points := (P.translatedBy_points δ hyp g).symm
  have movePolesK : α k '' P.points = N.poles.points := (Set.image_congr polesK).trans movePolesG
  have movePosK : α k P.positive = N.poles.positive := polesK _ (mem_insert _ _)
  obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf (movePolesG.symm ▸ N.apart)
  obtain ⟨L⟩ := P.nonempty_of_disjoint_translate δ hyp tf (movePolesK.symm ▸ N.apart)
  have nextG : C.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' B.trace := by
    rw [square, N.trace_eq]
    change v.mapTotalSheet (translateIdentity (g ^ (2 : ℕ))⁻¹) ⁻¹' A.trace = _
    rw [pow_two, preimage_inverse_deck_mul]
  have nextK : F.trace = v.mapTotalSheet (translateIdentity k⁻¹) ⁻¹' B.trace := by
    calc
      F.trace = v.mapTotalSheet (translateIdentity (k ^ (2 : ℕ))⁻¹) ⁻¹' A.trace :=
        prev.trans squareK.symm
      _ = _ := by rw [pow_two, preimage_inverse_deck_mul, ← middleK]
  have closed {h : G} (E : LocallyShortestAxis v h) (j : Bool) :
      closure (E.side j) = (E.side (!j))ᶜ :=
    closure_cutGeodesicSide_eq_compl_opposite E.positions dim j
  have reverseNested : closure (F.side (!i)) ⊆ A.side (!s) := by
    have complementary := outside
    rw [closed A s] at complementary
    rw [closed F (!i), Bool.not_not]
    simpa only [compl_compl] using compl_subset_compl.mpr complementary
  have lowerBand : closure (A.side (!s)) \ F.side (!i) = closure (F.side i) \ A.side s := by
    rw [closed A (!s), closed F i, Bool.not_not]
    ext z
    exact and_comm
  obtain ⟨⟨upper, upperOrbit⟩⟩ := exists_oneSidedPatternOnFragment_and_orbit_of_reversing_adjacent_triple
    base loops oneEnd dim δ hyp noThree A B C P N.poles H N.trace_eq nextG N.sides_eq
    movePolesG rfl N.apart N.meets (square.symm ▸ squareDisjoint) s s i N.forward reverse inside
  obtain ⟨⟨lower, lowerOrbit⟩⟩ := exists_oneSidedPatternOnFragment_and_orbit_of_reversing_adjacent_triple
    base loops oneEnd dim δ hyp noThree A B F P N.poles L middleK nextK sidesK
    movePolesK movePosK N.apart N.meets (prev.symm ▸ previousDisjoint) s (!s) (!i) N.forward reverse reverseNested
  rw [lowerBand] at lower lowerOrbit
  have start : F.geometricSideOrbit b i 0 = F.side i := F.geometricSideOrbit_zero b i
  have front {h : G} (E : LocallyShortestAxis v h) (j : Bool) :
      closure (E.side j) \ E.side j = E.trace :=
    closure_cutGeodesicSide_sdiff_eq_trace E.positions dim j
  have up : F.geometricSideOrbit b i 1 ⊆ A.side s := by
    rw [← side]
    exact subset_closure.trans inside
  have down : A.side s ⊆ F.geometricSideOrbit b i 0 := by
    rw [start]
    exact subset_closure.trans outside
  have finiteContact : (B.fragmentCutEdges F.trace).Finite := by
    apply (finite_cutEdges_with_point_in_compact B.positions compact).subset
    intro e he
    exact ⟨cutEdgePoint_mem_trace B.positions e, he⟩
  have finiteInitial : {e : RegularCutEdge v b B.shore |
      cutEdgePoint B.positions e ∈ closure (F.geometricSideOrbit b i 0) \ F.geometricSideOrbit b i 0}.Finite := by
    rw [start, front F i]
    exact finiteContact
  have stable := A.period_invariant_of_deck_translate B positions N.trace_eq
  have count := F.cutWeight_add_fragments_and_contacts B.finiteCut B.positions i (A.side s)
    stable last up down finiteInitial
  rw [start, ← side, front F i, front A s] at count
  refine ⟨F, C, i, lower, upper, lowerOrbit, upperOrbit, prev, square, side, inside, outside, last, ?_, ?_⟩
  · rw [B.fragmentCutEdges_inter_trace, B.fragmentCutEdges_inter_trace]
    exact count
  calc
    lower.weight + upper.weight ≤
      (B.fragmentCutEdges (closure (F.side i) \ A.side s)).ncard +
        (B.fragmentCutEdges (closure (A.side s) \ C.side i)).ncard := by
          have lowerWeight := lower.weight_le
          have upperWeight := upper.weight_le
          rw [B.fragmentCutEdges_inter_trace] at lowerWeight upperWeight
          exact Nat.add_le_add lowerWeight upperWeight
    _ = _ := count

/-- The complementary patterns and their fundamental strip, with
the possible boundary contacts in their weight count. -/
theorem exists_oneSidedPatterns_and_period_in_good_reversing_crossing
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
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let k := g * a⁻¹
    let b := MulAut.conj g a
    let d := MulAut.conj (k * g) a
    let B := N.middle
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool)
      (lower : OneSidedPatternOnFragment B k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (upper : OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side s) \ C.side i))),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      C.side i = F.geometricSideOrbit b i 1 ∧
      closure (C.side i) ⊆ A.side s ∧ closure (A.side s) ⊆ F.side i ∧
      (∀ z : CosetCover v (1 : G), ∃ last : ℤ, ∀ n, z ∈ F.geometricSideOrbit b i n ↔ n ≤ last) ∧
      (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard +
        (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard =
          (crossingEdges (liftedGraph v b) B.shore).ncard +
            (B.fragmentCutEdges F.trace).ncard + (B.fragmentCutEdges A.trace).ncard ∧
      lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v b) B.shore).ncard +
        (B.fragmentCutEdges F.trace).ncard + (B.fragmentCutEdges A.trace).ncard := by
  obtain ⟨F, C, i, lower, upper, _, _, prev, square, side, inside, outside, last, count, bound⟩ :=
    exists_oneSidedPatterns_and_orbits_and_period_in_good_reversing_crossing tf base loops oneEnd dim δ hyp noThree
      positions N reverse squareDisjoint previousDisjoint
  exact ⟨F, C, i, lower, upper, prev, square, side, inside, outside, last, count, bound⟩

/-- The paired one-sided patterns and their bounds in terms of the period weight. -/
theorem exists_oneSidedPatterns_in_good_reversing_crossing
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
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let k := g * a⁻¹
    let b := MulAut.conj g a
    let d := MulAut.conj (k * g) a
    let B := N.middle
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool)
      (lower : OneSidedPatternOnFragment B k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (upper : OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side s) \ C.side i))),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard +
        (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard =
          (crossingEdges (liftedGraph v b) B.shore).ncard +
            (B.fragmentCutEdges F.trace).ncard + (B.fragmentCutEdges A.trace).ncard ∧
      lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v b) B.shore).ncard +
        (B.fragmentCutEdges F.trace).ncard + (B.fragmentCutEdges A.trace).ncard := by
  obtain ⟨F, C, i, lower, upper, prev, square, _, _, _, _, count, bound⟩ :=
    exists_oneSidedPatterns_and_period_in_good_reversing_crossing tf base loops oneEnd dim δ hyp noThree
      positions N reverse squareDisjoint previousDisjoint
  exact ⟨F, C, i, lower, upper, prev, square, count, bound⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_oneSidedPatterns_in_good_reversing_crossing

#print axioms WellNestedWordProblem.Classification.exists_oneSidedPatterns_and_period_in_good_reversing_crossing
