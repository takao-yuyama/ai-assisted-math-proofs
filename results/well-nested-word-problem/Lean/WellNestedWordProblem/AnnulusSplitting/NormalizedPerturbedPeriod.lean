import WellNestedWordProblem.AnnulusSplitting.PerturbedPeriodAccounting
import WellNestedWordProblem.AnnulusSplitting.CrossingFragmentGeometry
import WellNestedWordProblem.AnnulusSplitting.AdjacentFragment
import WellNestedWordProblem.AnnulusSplitting.PeriodicContactSaving

/-! Express the actual middle strip of a normalized crossing in the
reference cyclic cover, so that the same perturbation can be used for
the period accounting and the local length comparison. -/

namespace WellNestedWordProblem.Classification

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary
open scoped Topology UpperHalfPlane

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedPerturbedPeriod {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "Cover" => CosetCover v (1 : G)

set_option maxHeartbeats 2600000 in
/-- Pulling the middle strip back to the reference axis expresses its
initial and intermediate sides as two deck translates of the original
periodic placement. The initial side retains its last-index property. -/
theorem exists_pulledBack_period_strip_of_normalized_crossing
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let u := g⁻¹ * a
    ∃ i : Bool, (∀ k : ℤ, a ^ k ≠ u) ∧ (∀ k : ℤ, a ^ k ≠ g) ∧
      (∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit a (periodicCutSide p u i) n ↔ n ≤ last) ∧
      closure (geometricDeckOrbit a (periodicCutSide p u i) 1) ⊆ periodicCutSide p g s ∧
      closure (periodicCutSide p g s) ⊆ geometricDeckOrbit a (periodicCutSide p u i) 0 := by
  let g := N.deck
  let b := MulAut.conj g a
  let u := g⁻¹ * a
  let f := regularDeckHomeomorph v g
  obtain ⟨F, C, sign, previous, _, next, inside, outside, threshold, _⟩ :=
    good_crossing_closure_side_chain_and_period tf ambient oneEnd dim δ hyp
      positions N squareDisjoint previousDisjoint
  have previousTrace : F.trace = v.mapTotalSheet (translateIdentity (b⁻¹ * g ^ 2)⁻¹) ⁻¹' A.trace :=
    previous
  obtain ⟨i, initialSide⟩ :=
    A.exists_side_eq_deck_preimage_of_trace F (b⁻¹ * g ^ 2)⁻¹ ambient dim sign previousTrace
  have phase (n : ℤ) : f ⁻¹' F.geometricSideOrbit b sign n =
      geometricDeckOrbit a (periodicCutSide p u i) n := by
    change v.mapTotalSheet (translateIdentity g) ⁻¹'
      (v.mapTotalSheet (translateIdentity (b ^ n)⁻¹) ⁻¹' F.side sign) = _
    rw [initialSide]
    simp only [preimage_preimage]
    change ((v.mapTotalSheet (translateIdentity (b⁻¹ * g ^ 2)⁻¹) ∘
      v.mapTotalSheet (translateIdentity (b ^ n)⁻¹)) ∘ v.mapTotalSheet (translateIdentity g)) ⁻¹'
        A.side i = _
    have groupEq : (b⁻¹ * g ^ 2)⁻¹ * (b ^ n)⁻¹ * g = u * (a ^ n)⁻¹ := by
      rw [show b ^ n = MulAut.conj g (a ^ n) from (map_zpow (MulAut.conj g) a n).symm]
      change (((g * a * g⁻¹)⁻¹ * g ^ 2)⁻¹ * (g * a ^ n * g⁻¹)⁻¹ * g) =
        (g⁻¹ * a) * (a ^ n)⁻¹
      group
    rw [← mapTotalSheet_deck_mul, ← mapTotalSheet_deck_mul, groupEq]
    change v.mapTotalSheet (translateIdentity (u * (a ^ n)⁻¹)) ⁻¹' cutGeodesicSide v 1 A.positions i =
      geometricDeckOrbit a (periodicCutSide p u i) n
    rw [positions]
    exact (geometricDeckOrbit_periodicCutSide p a u i n).symm
  have middle : f ⁻¹' A.side s = periodicCutSide p g s := by
    change v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicSide v 1 A.positions s = _
    rw [positions]
  have outsideG (n : ℤ) (equal : a ^ n = g) : False := by
    have onPole : P.positive ∈ P.points := mem_insert _ _
    have fixed := P.period_zpow_fixes δ hyp n onPole
    rw [equal] at fixed
    apply Set.disjoint_left.mp N.apart onPole
    change P.positive ∈ (P.translatedBy δ hyp g).points
    rw [AxisPoles.translatedBy_points]
    exact ⟨P.positive, onPole, fixed⟩
  have outsideU (n : ℤ) (equal : a ^ n = u) : False := by
    apply outsideG (1 - n)
    rw [zpow_sub, zpow_one, equal]
    change a * (g⁻¹ * a)⁻¹ = g
    group
  refine ⟨i, outsideU, outsideG, fun z => ?_, ?_, ?_⟩
  · obtain ⟨last, hs⟩ := threshold (f z)
    exact ⟨last, fun n => (phase n) ▸ hs n⟩
  · rw [← phase 1, ← middle, ← f.preimage_closure, ← next]
    exact preimage_mono inside
  · rw [← phase 0, ← middle, ← f.preimage_closure, F.geometricSideOrbit_zero]
    exact preimage_mono outside

set_option maxHeartbeats 2400000 in
/-- In the reference cover, a normalized crossing with no transverse
face supplies two germs of a departing contact in a common face. -/
theorem exists_departing_contact_of_normalized_crossing
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {δ : ℕ} {hyp : Rips.FourPoint (wordDistance m) δ}
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (noTransverse :
      let U := regularCutSide v a A.shore
      let E : CutEdge v 1 (translateVertex N.deck ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
        sheetCutEdgeEquiv v 1 (identityDeckSheet N.deck) (identityDeckSheet_action N.deck)
      ∀ f : CoverCell v 1 3, ¬ cutFaceChordsCross v 1 A.positions (A.positions ∘ E) f) :
    let g := N.deck
    let U := regularCutSide v a A.shore
    let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    ∃ (first : CutGerm v 1 U) (second : CutGerm v 1 (translateVertex g ⁻¹' U)),
      first.face = second.face ∧ cutEdgeCell v 1 _ first.vertex = cutEdgeCell v 1 _ second.vertex ∧
      cutGermPoint v 1 A.positions first = cutGermPoint v 1 (A.positions ∘ E) second ∧
      cutGermPoint v 1 A.positions ((cutNormalType v 1 U).other first) ≠
        cutGermPoint v 1 (A.positions ∘ E) ((cutNormalType v 1 (translateVertex g ⁻¹' U)).other second) := by
  let g := N.deck
  let U := regularCutSide v a A.shore
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  let r := A.positions
  let f := regularDeckHomeomorph v g
  have moved : cutGeodesicTrace v 1 (r ∘ E) = f ⁻¹' A.trace := by
    exact (cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet g) (identityDeckSheet_action g) A.positions).symm
  have meets : (cutGeodesicTrace v 1 r ∩ cutGeodesicTrace v 1 (r ∘ E)).Nonempty := by
    obtain ⟨z, onA, onB⟩ := N.meets
    refine ⟨f.symm z, ?_, ?_⟩
    · have broughtBack : z ∈ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace :=
        N.trace_eq ▸ onB
      exact broughtBack
    · rw [moved]
      change f (f.symm z) ∈ A.trace
      rwa [f.apply_symm_apply]
  have proper : ¬ cutGeodesicTrace v 1 (r ∘ E) ⊆ cutGeodesicTrace v 1 r := by
    intro contains
    have subset : A.trace ⊆ N.middle.trace := by
      intro z onA
      have movedPoint : f.symm z ∈ cutGeodesicTrace v 1 (r ∘ E) := by
        rw [moved]
        change f (f.symm z) ∈ A.trace
        rwa [f.apply_symm_apply]
      exact N.trace_eq.symm ▸ contains movedPoint
    have compact := isCompact_regularCutGeodesicTraces_inter v a (MulAut.conj g a)
      N.trivial_common_period A.finiteCut N.middle.finiteCut A.positions N.middle.positions
    change IsCompact (A.trace ∩ N.middle.trace) at compact
    rw [inter_eq_left.mpr subset] at compact
    exact not_isCompact_regularCutGeodesicTrace v a P.live A.edge A.positions compact
  have connected : IsPreconnected (cutGeodesicTrace v 1 (r ∘ E)) := by
    apply IsConnected.isPreconnected
    apply IsPathConnected.isConnected
    exact isPathConnected_cutGeodesicTrace v 1 (r ∘ E) ⟨E.symm A.edge⟩
      (midpointGraph_preconnected_deckPullback v g A.connected)
  exact exists_cutGerms_with_distinct_partners_of_nontransverse_intersection r (r ∘ E)
    dim connected meets proper noTransverse

set_option maxHeartbeats 2900000 in
/-- If the intersection with the intermediate boundary has no
transverse face, one perturbation both preserves the actual strip
accounting and gives a linear saving at a departing contact. -/
theorem exists_affine_contact_saving_with_normalized_period_accounting
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    (c : ShortestCut v a A.shore) (positions : A.positions = c.positions ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (noTransverse :
      let U := regularCutSide v a A.shore
      let E : CutEdge v 1 (translateVertex N.deck ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
        sheetCutEdgeEquiv v 1 (identityDeckSheet N.deck) (identityDeckSheet_action N.deck)
      ∀ f : CoverCell v 1 3, ¬ cutFaceChordsCross v 1 A.positions (A.positions ∘ E) f) :
    let g := N.deck
    let u := g⁻¹ * a
    let U := regularCutSide v a A.shore
    let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    ∃ (i : Bool) (first : CutGerm v 1 U) (second : CutGerm v 1 (translateVertex g ⁻¹' U)),
      first.face = second.face ∧ cutEdgeCell v 1 _ first.vertex = cutEdgeCell v 1 _ second.vertex ∧
      ∃ (velocity : CutEdge v a A.shore → ℝ) (margin : ℝ),
        Function.Injective velocity ∧ 0 < margin ∧
        ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
          let q := affineCutPositions c.positions velocity t
          let r := q ∘ projectRegularCutEdge v a
          let O := geometricDeckOrbit a (periodicCutSide q u i) 0
          let M := periodicCutSide q g s
          let I := geometricDeckOrbit a (periodicCutSide q u i) 1
          let L := closure O \ M
          let R := closure M \ I
          let Z := cutGeodesicTrace v 1 r
          let x := cutGermPoint v 1 r first
          let y := cutGermPoint v 1 (r ∘ E) second
          let x' := cutGermPoint v 1 r ((cutNormalType v 1 U).other first)
          let y' := cutGermPoint v 1 (r ∘ E) ((cutNormalType v 1 (translateVertex g ⁻¹' U)).other second)
          Function.Injective (fun e => cutCoordinate v a e (q e)) ∧
          closure I ⊆ M ∧ closure M ⊆ O ∧
          {e : RegularCutEdge v a A.shore | cutEdgePoint r e ∈ L}.ncard +
            {e : RegularCutEdge v a A.shore | cutEdgePoint r e ∈ R}.ncard =
              (crossingEdges (liftedGraph v a) A.shore).ncard ∧
          IdealTriangle.Projective.ChordsCross x x' y y' ∧
          (projectedCutLength c.cut q (Z ∩ L) + projectedCutLength c.cut q (Z ∩ R) -
              cutTotalLength v a c.cut c.positions) + margin * t <
            (dist x x' + dist y y') - (dist y x' + dist x y') := by
  let g := N.deck
  let U := regularCutSide v a A.shore
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  let u := g⁻¹ * a
  obtain ⟨i, outsideU, outsideG, last, inner, outer⟩ :=
    exists_pulledBack_period_strip_of_normalized_crossing tf ambient oneEnd dim δ hyp
      positions N squareDisjoint previousDisjoint
  obtain ⟨first, second, face, cell, contact, separates⟩ :=
    exists_departing_contact_of_normalized_crossing dim N noTransverse
  rw [positions] at contact separates
  obtain ⟨velocity, margin, injective, positive, savings⟩ :=
    c.exists_affine_perturbation_with_deck_contact_saving g outsideG first second face cell contact separates
  refine ⟨i, first, second, face, cell, velocity, margin, injective, positive, ?_⟩
  have accounting := eventually_affineCutPositions_closedFragments_weight_length dim c.cut c.positions velocity
    injective u g i s outsideU outsideG last inner outer
  filter_upwards [accounting, savings, self_mem_nhdsWithin]
    with t ⟨distinct, hi, ho, _, count, period⟩ ⟨_, saving⟩ atPositiveTime
  let q := affineCutPositions c.positions velocity t
  have zeroOrMore : 0 ≤ cutTotalLength v a c.cut q - cutTotalLength v a c.cut c.positions :=
    sub_nonneg.mpr (c.shortest A.shore c.cut q rfl)
  have strict : 0 < (cutTotalLength v a c.cut q - cutTotalLength v a c.cut c.positions) + margin * t :=
    add_pos_of_nonneg_of_pos zeroOrMore (mul_pos positive atPositiveTime)
  have cross := cutGermChordsCross_of_exchange_shorter
    (q ∘ projectRegularCutEdge v a) ((q ∘ projectRegularCutEdge v a) ∘ E)
    first second face cell (sub_pos.mp (strict.trans saving))
  refine ⟨distinct, hi, ho, count, cross, ?_⟩
  rw [period]
  exact saving

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_pulledBack_period_strip_of_normalized_crossing
#print axioms WellNestedWordProblem.Classification.exists_affine_contact_saving_with_normalized_period_accounting

#print axioms WellNestedWordProblem.Classification.exists_departing_contact_of_normalized_crossing
