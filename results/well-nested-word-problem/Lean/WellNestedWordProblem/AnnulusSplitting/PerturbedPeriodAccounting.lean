import WellNestedWordProblem.AnnulusSplitting.AffineDeckNesting
import WellNestedWordProblem.AnnulusSplitting.ClosedFragmentLength
import WellNestedWordProblem.AnnulusSplitting.GeometricFragmentWeight
import WellNestedWordProblem.AnnulusSplitting.TransverseDeckPositions

/-! The two closed fragments of a perturbed periodic cut still
represent one period in weight and hyperbolic length. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPerturbedPeriodAccounting {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)
local notation "U" => regularCutSide v a S
local notation "π" => projectRegularCutEdge v a

theorem geometricDeckOrbit_periodicCutSide (p : CutEdge v a S → EdgePosition)
    (b u : G) (i : Bool) (n : ℤ) :
    geometricDeckOrbit b (periodicCutSide p u i) n = periodicCutSide p (u * (b ^ n)⁻¹) i := by
  change v.mapTotalSheet (translateIdentity (b ^ n)⁻¹) ⁻¹'
      (v.mapTotalSheet (translateIdentity u) ⁻¹' cutGeodesicSide v 1 (p ∘ π) i) = _
  rw [preimage_preimage]
  change (v.mapTotalSheet (translateIdentity u) ∘ v.mapTotalSheet (translateIdentity (b ^ n)⁻¹)) ⁻¹'
    cutGeodesicSide v 1 (p ∘ π) i = _
  rw [← mapTotalSheet_deck_mul]

set_option maxHeartbeats 1800000 in
/-- If the translated strip boundaries have last indices and distinct
canonical markers, the two closed pieces account for exactly one
period, even when the positions are not locally shortest. -/
theorem periodicCutSide_closedFragments_weight_length
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (u w : G) (i j : Bool)
    (outsideInitial : ∀ k : ℤ, a ^ k ≠ u) (outsideMiddle : ∀ k : ℤ, a ^ k ≠ w)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (last : ∀ z : Cover, ∃ last : ℤ, ∀ n,
      z ∈ geometricDeckOrbit a (periodicCutSide p u i) n ↔ n ≤ last)
    (inside : geometricDeckOrbit a (periodicCutSide p u i) 1 ⊆ periodicCutSide p w j)
    (outside : periodicCutSide p w j ⊆ geometricDeckOrbit a (periodicCutSide p u i) 0) :
    let r := p ∘ π
    let O := geometricDeckOrbit a (periodicCutSide p u i) 0
    let M := periodicCutSide p w j
    let I := geometricDeckOrbit a (periodicCutSide p u i) 1
    let L := closure O \ M
    let R := closure M \ I
    let Z := cutGeodesicTrace v 1 r
    {e : RegularCutEdge v a S | cutEdgePoint r e ∈ L}.ncard +
        {e : RegularCutEdge v a S | cutEdgePoint r e ∈ R}.ncard = (crossingEdges (liftedGraph v a) S).ncard ∧
      projectedCutLength cut p (Z ∩ L) + projectedCutLength cut p (Z ∩ R) = cutTotalLength v a cut p := by
  let r := p ∘ π
  let E (h : G) : CutEdge v 1 (translateVertex h ⁻¹' U) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet h) (identityDeckSheet_action h)
  let O := periodicCutSide p u i
  let M := periodicCutSide p w j
  have origin : geometricDeckOrbit a O 0 = O := by
    rw [geometricDeckOrbit_periodicCutSide, zpow_zero, inv_one, mul_one]
  have boundary (h : G) (s : Bool) :
      closure (periodicCutSide p h s) \ periodicCutSide p h s = cutGeodesicTrace v 1 (r ∘ E h) := by
    have side : periodicCutSide p h s = cutGeodesicSide v 1 (r ∘ E h) s :=
      cutGeodesicSide_deckPullback r h dim s
    rw [side]
    exact closure_cutGeodesicSide_sdiff_eq_trace (r ∘ E h) dim s
  have boundaryO : closure (geometricDeckOrbit a O 0) \ geometricDeckOrbit a O 0 =
      cutGeodesicTrace v 1 (r ∘ E u) := by
    rw [origin]
    exact boundary u i
  have avoids (h : G) (outsideH : ∀ k : ℤ, a ^ k ≠ h) (e : RegularCutEdge v a S) :
      cutEdgePoint r e ∉ cutGeodesicTrace v 1 (r ∘ E h) := by
    have moved : v.mapTotalSheet (translateIdentity h) ⁻¹' cutGeodesicTrace v 1 r =
        cutGeodesicTrace v 1 (r ∘ E h) :=
      cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet h) (identityDeckSheet_action h) r
    rw [← moved]
    exact (transverse_intersection_of_distinct_canonical_cut_positions p distinct h outsideH).2 e
  have openO : IsOpen O := (isOpen_cutGeodesicSide v 1 r dim i).preimage (continuous_mapTotalSheet_deck u)
  have openM : IsOpen M := (isOpen_cutGeodesicSide v 1 r dim j).preimage (continuous_mapTotalSheet_deck w)
  refine ⟨?_, projectedCutLength_add_closed_geometricDeckOrbit_fragments O openO cut p M openM
    last inside outside (r ∘ E u) (r ∘ E w) boundaryO (boundary w j)
    (avoids u outsideInitial) (avoids w outsideMiddle)⟩
  apply cutWeight_add_geometricDeckOrbit_fragments O cut r M (cutGeodesicTrace_lift_period_preimage v p)
    last inside outside
  · rw [boundaryO]
    exact avoids u outsideInitial
  · rw [boundary w j]
    exact avoids w outsideMiddle

set_option maxHeartbeats 1800000 in
/-- The fundamental strip, its intermediate shore and its exact period
counts persist simultaneously along any small affine motion that
separates the cut coordinates. -/
theorem eventually_affineCutPositions_closedFragments_weight_length
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (velocity : CutEdge v a S → ℝ)
    (injective : Function.Injective velocity) (u w : G) (i j : Bool)
    (outsideInitial : ∀ k : ℤ, a ^ k ≠ u) (outsideMiddle : ∀ k : ℤ, a ^ k ≠ w)
    (last : ∀ z : Cover, ∃ last : ℤ, ∀ n,
      z ∈ geometricDeckOrbit a (periodicCutSide p u i) n ↔ n ≤ last)
    (inside : closure (geometricDeckOrbit a (periodicCutSide p u i) 1) ⊆ periodicCutSide p w j)
    (outside : closure (periodicCutSide p w j) ⊆ geometricDeckOrbit a (periodicCutSide p u i) 0) :
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      let q := affineCutPositions p velocity t
      let r := q ∘ π
      let O := geometricDeckOrbit a (periodicCutSide q u i) 0
      let M := periodicCutSide q w j
      let I := geometricDeckOrbit a (periodicCutSide q u i) 1
      let L := closure O \ M
      let R := closure M \ I
      let Z := cutGeodesicTrace v 1 r
      Function.Injective (fun e => cutCoordinate v a e (q e)) ∧
      closure I ⊆ M ∧ closure M ⊆ O ∧
      (∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit a (periodicCutSide q u i) n ↔ n ≤ last) ∧
      {e : RegularCutEdge v a S | cutEdgePoint r e ∈ L}.ncard +
        {e : RegularCutEdge v a S | cutEdgePoint r e ∈ R}.ncard = (crossingEdges (liftedGraph v a) S).ncard ∧
      projectedCutLength cut q (Z ∩ L) + projectedCutLength cut q (Z ∩ R) = cutTotalLength v a cut q := by
  filter_upwards [eventually_affineCutPositions_preserve_deck_nesting dim cut p velocity injective]
    with t ⟨distinct, preserves⟩
  let q := affineCutPositions p velocity t
  let O := periodicCutSide q u i
  let M := periodicCutSide q w j
  have inner : closure (geometricDeckOrbit a O 1) ⊆ M := by
    rw [geometricDeckOrbit_periodicCutSide] at inside ⊢
    exact preserves _ _ _ _ inside
  have outer : closure M ⊆ geometricDeckOrbit a O 0 := by
    rw [geometricDeckOrbit_periodicCutSide] at outside ⊢
    exact preserves _ _ _ _ outside
  have first : geometricDeckOrbit a O 1 ⊆ geometricDeckOrbit a O 0 :=
    ((subset_closure.trans inner).trans subset_closure).trans outer
  have nested := geometricDeckOrbit_antitone_of_first_subset a O first
  have threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit a O n ↔ n ≤ last := by
    have newNested : Antitone (fun n : ℤ => periodicCutSide q (u * (a ^ n)⁻¹) i) := by
      intro x y h
      change periodicCutSide q (u * (a ^ y)⁻¹) i ⊆ periodicCutSide q (u * (a ^ x)⁻¹) i
      rw [← geometricDeckOrbit_periodicCutSide q a u i x, ← geometricDeckOrbit_periodicCutSide q a u i y]
      exact nested h
    simp only [O, geometricDeckOrbit_periodicCutSide] at last ⊢
    exact periodicCutSide_last_of_nested dim (fun n => u * (a ^ n)⁻¹) i last newNested
  exact ⟨distinct, inner, outer, threshold, periodicCutSide_closedFragments_weight_length dim cut q u w i j
    outsideInitial outsideMiddle distinct threshold (subset_closure.trans inner) (subset_closure.trans outer)⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.periodicCutSide_closedFragments_weight_length
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_affineCutPositions_closedFragments_weight_length
