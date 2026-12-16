import WellNestedWordProblem.AnnulusSplitting.ReversingFragmentPair
import WellNestedWordProblem.AnnulusSplitting.TransverseDeckPositions

/-! For a normalized reversing crossing with distinct coordinates
downstairs, the two clipped fragments need no weight correction. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingTransverseWeight {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

set_option maxHeartbeats 1800000 in
/-- The cut points of the middle trace avoid the two boundaries
which would contribute corrections to its period weight. -/
theorem normalized_crossing_cutPoints_avoid_boundaries
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (previousDisjoint : Disjoint A.trace N.previousTrace) :
    ∀ e : RegularCutEdge v (MulAut.conj N.deck a) N.middle.shore,
      cutEdgePoint N.middle.positions e ∉ A.trace ∧
      cutEdgePoint N.middle.positions e ∉ N.previousTrace := by
  let α := boundaryAction m δ hyp
  let g := N.deck
  let b := MulAut.conj g a
  let k := g * a⁻¹
  let l := g⁻¹ * k * g
  let B := N.middle
  obtain ⟨product, _, _, _, _⟩ := normalized_crossing_previous_transport dim δ hyp positions N
  have invOutside (r : ℤ) (eq : a ^ r = g⁻¹) : False := by
    have move : g = a ^ (-r) := by rw [zpow_neg, eq, inv_inv]
    have hp : P.positive ∈ P.points := mem_insert _ _
    have fixed := P.period_zpow_fixes δ hyp (-r) hp
    have same : α g P.positive = P.positive := move.symm ▸ fixed
    apply Set.disjoint_left.mp N.apart hp
    change P.positive ∈ (P.translatedBy δ hyp g).points
    rw [AxisPoles.translatedBy_points]
    exact ⟨P.positive, hp, same⟩
  have conjOutside (r : ℤ) (eq : a ^ r = l) : False := by
    have move : k * g = g * a ^ r := by
      rw [eq]
      change k * g = g * (g⁻¹ * k * g)
      group
    have previous : N.previousTrace = B.trace := by
      change v.mapTotalSheet (translateIdentity (b⁻¹ * g ^ 2)⁻¹) ⁻¹' A.trace = B.trace
      rw [← product, move, A.trace_translate_right_period positions g r, ← N.trace_eq]
    obtain ⟨x, first, central⟩ := N.meets
    exact Set.disjoint_left.mp previousDisjoint first (previous.symm ▸ central)
  intro e
  let w := cutEdgePoint B.positions e
  have onB : w ∈ B.trace := cutEdgePoint_mem_trace B.positions e
  have noContact (h : G) (outside : ∀ r : ℤ, a ^ r ≠ h)
      (z : Cover) (same : z.1 = w.1) (first : z ∈ A.trace)
      (second : z ∈ v.mapTotalSheet (translateIdentity h) ⁻¹' A.trace) : False := by
    have traceA : A.trace = cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) :=
      congrArg (cutGeodesicTrace v 1) positions
    rw [traceA] at first second
    obtain ⟨f, _, active⟩ :=
      (transverse_intersection_of_distinct_canonical_cut_positions p distinct h outside).1 z ⟨first, second⟩
    exact not_all_active_in_triangle_of_cutEdgePoint B.positions e same f active
  constructor
  · intro onA
    exact noContact g⁻¹ invOutside w rfl onA (N.trace_eq ▸ onB)
  · intro onPrevious
    let z := v.mapTotalSheet (translateIdentity g⁻¹) w
    have lifted : w ∈ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace := N.trace_eq ▸ onB
    have onA : z ∈ A.trace := lifted
    have second : z ∈ v.mapTotalSheet (translateIdentity l⁻¹) ⁻¹' A.trace := by
      change (v.mapTotalSheet (translateIdentity l⁻¹) ∘
        v.mapTotalSheet (translateIdentity g⁻¹)) w ∈ A.trace
      rw [← mapTotalSheet_deck_mul,
        show l⁻¹ * g⁻¹ = (k * g)⁻¹ by change (g⁻¹ * k * g)⁻¹ * g⁻¹ = _; group, product]
      exact onPrevious
    have invConjOutside (r : ℤ) (eq : a ^ r = l⁻¹) : False := by
      apply conjOutside (-r)
      rw [zpow_neg, eq, inv_inv]
    exact noContact l⁻¹ invConjOutside z rfl onA second

set_option maxHeartbeats 1800000 in
/-- Generic positions eliminate the contact correction. The two
one-sided patterns together have at most one period's weight. -/
theorem exists_oneSidedPatterns_in_good_reversing_crossing_weight_le_period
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
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool)
      (lower : OneSidedPatternOnFragment B k (B.trace ∩ (closure (F.side i) \ A.side s)))
      (upper : OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side s) \ C.side i))),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      (B.fragmentCutEdges (B.trace ∩ (closure (F.side i) \ A.side s))).ncard +
        (B.fragmentCutEdges (B.trace ∩ (closure (A.side s) \ C.side i))).ncard =
          (crossingEdges (liftedGraph v b) B.shore).ncard ∧
      lower.weight + upper.weight ≤ (crossingEdges (liftedGraph v b) B.shore).ncard := by
  obtain ⟨F, C, i, lower, upper, previous, square, count, bound⟩ :=
    exists_oneSidedPatterns_in_good_reversing_crossing tf base loops oneEnd dim δ hyp noThree
      positions N reverse squareDisjoint previousDisjoint
  have avoids := normalized_crossing_cutPoints_avoid_boundaries dim δ hyp positions distinct N previousDisjoint
  have initial : N.middle.fragmentCutEdges F.trace = ∅ := by
    rw [previous]
    exact eq_empty_iff_forall_notMem.mpr fun e => (avoids e).2
  have middle : N.middle.fragmentCutEdges A.trace = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun e => (avoids e).1
  rw [initial, middle, ncard_empty, add_zero, add_zero] at count bound
  exact ⟨F, C, i, lower, upper, previous, square, count, bound⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.normalized_crossing_cutPoints_avoid_boundaries
#print axioms WellNestedWordProblem.Classification.exists_oneSidedPatterns_in_good_reversing_crossing_weight_le_period
