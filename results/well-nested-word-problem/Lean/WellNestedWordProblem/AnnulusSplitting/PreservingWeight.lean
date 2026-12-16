import WellNestedWordProblem.AnnulusSplitting.PreservingEssentialCut
import WellNestedWordProblem.AnnulusSplitting.RepositionedOrbitSupport
import WellNestedWordProblem.AnnulusSplitting.NormalizedLowerAlternation

/-! The two essential cuts of a preserving crossing together use at
most the weight of one period of the reference axis. -/

namespace WellNestedWordProblem.Classification

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingWeight {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "Cover" => CosetCover v (1 : G)

omit [Fintype V] in
private theorem crossing_weight_le_of_supported
    {b : G} {W : Set (V × Schreier.Vertex b)} {I : Type} {M : Set I}
    (finite : M.Finite) (project : I → CoverCell v b 2)
    (supported : range (cutNormalType v b W).edge ⊆ project '' M) :
    (crossingEdges (liftedGraph v b) W).ncard ≤ M.ncard := by
  calc
    (crossingEdges (liftedGraph v b) W).ncard = (range (cutNormalType v b W).edge).ncard :=
      (Set.ncard_range_of_injective (cutEdgeCell_injective (v := v) (a := b) W)).symm
    _ ≤ (project '' M).ncard := Set.ncard_le_ncard supported (finite.image project)
    _ ≤ M.ncard := Set.ncard_image_le finite

private theorem periodicCutSide_inner_mul_inv {a : G} {S : Set (V × Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (g : G) (s : Bool) :
    geometricDeckOrbit a (periodicCutSide p (g⁻¹ * a) s) 1 = periodicCutSide p g⁻¹ s := by
  rw [geometricDeckOrbit_periodicCutSide, zpow_one, mul_assoc, mul_inv_cancel, mul_one]

set_option maxHeartbeats 2500000 in
/-- In a preserving crossing the inner signed side of the reference
period strip is the small side of the square translate. -/
private theorem preserving_period_strip_sign
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {a g : G} (A : LocallyShortestAxis v a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (s i : Bool) (apart : Disjoint (closure (A.geometricSideOrbit g (!s) (-1)))
      (closure (A.geometricSideOrbit g (!s) 1)))
    (inside : closure (geometricDeckOrbit a (periodicCutSide p (g⁻¹ * a) i) 1) ⊆ periodicCutSide p g s) :
    i = !s := by
  let M := periodicCutSide p g s
  have proper : M ≠ univ := by
    obtain ⟨z, hz⟩ := (A.pathConnected_side ambient (!s)).isConnected.1
    let f := regularDeckHomeomorph v g
    intro all
    have on : f.symm z ∈ M := all.symm ▸ mem_univ _
    change f (f.symm z) ∈ cutGeodesicSide v 1 (p ∘ projectRegularCutEdge v a) s at on
    rw [f.apply_symm_apply, ← positions] at on
    cases s
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions) hz on
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions) on hz
  have closedApart : Disjoint (closure (periodicCutSide p g (!s))) (closure (periodicCutSide p g⁻¹ (!s))) := by
    change Disjoint
      (closure (v.mapTotalSheet (translateIdentity (g ^ (-1 : ℤ))⁻¹) ⁻¹' A.side (!s)))
      (closure (v.mapTotalSheet (translateIdentity (g ^ (1 : ℤ))⁻¹) ⁻¹' A.side (!s))) at apart
    simpa only [zpow_neg_one, inv_inv, zpow_one, LocallyShortestAxis.side, positions] using apart
  have other : closure (periodicCutSide p g⁻¹ (!s)) ⊆ M := by
    intro z hz
    have away := Set.disjoint_left.mp closedApart.symm hz
    rw [closure_periodicCutSide_eq_compl_opposite dim p g (!s), Bool.not_not] at away
    exact not_not.mp away
  rw [periodicCutSide_inner_mul_inv] at inside
  exact periodicCutSide_sign_eq_of_closed_sides_subset dim p g⁻¹ proper inside other

set_option maxHeartbeats 3000000 in
private theorem finite_period_piece_markers
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {a : G} {S : Set (V × Schreier.Vertex a)}
    (cut : FiniteCut (liftedGraph v a) S) (q : CutEdge v a S → EdgePosition)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (q e)))
    (u g : G) (i s : Bool) (outsideU : ∀ k : ℤ, a ^ k ≠ u)
    (last : ∀ z : Cover, ∃ last : ℤ, ∀ n,
      z ∈ geometricDeckOrbit a (periodicCutSide q u i) n ↔ n ≤ last)
    (inside : geometricDeckOrbit a (periodicCutSide q u i) 1 ⊆ periodicCutSide q g s)
    (outside : closure (periodicCutSide q g s) ⊆ periodicCutSide q u i) :
    let r := q ∘ projectRegularCutEdge v a
    let O := periodicCutSide q u i
    let M := periodicCutSide q g s
    let I := geometricDeckOrbit a O 1
    {e : RegularCutEdge v a S | cutEdgePoint r e ∈ closure O \ M}.Finite ∧
      {e : RegularCutEdge v a S | cutEdgePoint r e ∈ closure M \ I}.Finite := by
  let r := q ∘ projectRegularCutEdge v a
  let O := periodicCutSide q u i
  let M := periodicCutSide q g s
  let I := geometricDeckOrbit a O 1
  let T := {e : RegularCutEdge v a S | cutEdgePoint r e ∈ geometricDeckOrbit a O 0 \ I}
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  have bij := project_cutEdges_in_geometricDeckOrbit_strip_bijective O r
    (cutGeodesicTrace_lift_period_preimage v q) last
  let _ : Finite T := Finite.of_injective _ bij.injective
  have finite : T.Finite := Set.toFinite _
  have avoids (e : RegularCutEdge v a S) : cutEdgePoint r e ∉ closure O \ O := by
    let E : CutEdge v 1 (translateVertex u ⁻¹' regularCutSide v a S) ≃ RegularCutEdge v a S :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet u) (identityDeckSheet_action u)
    have side : O = cutGeodesicSide v 1 (r ∘ E) i := cutGeodesicSide_deckPullback r u dim i
    have boundary : closure O \ O = cutGeodesicTrace v 1 (r ∘ E) := by
      rw [side, closure_cutGeodesicSide_sdiff_eq_trace (r ∘ E) dim i]
    have pulled : v.mapTotalSheet (translateIdentity u) ⁻¹' cutGeodesicTrace v 1 r =
        cutGeodesicTrace v 1 (r ∘ E) :=
      cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet u) (identityDeckSheet_action u) r
    rw [boundary, ← pulled]
    exact (transverse_intersection_of_distinct_canonical_cut_positions q distinct u outsideU).2 e
  refine ⟨finite.subset ?_, finite.subset ?_⟩
  · rintro e ⟨atOuter, offM⟩
    change cutEdgePoint r e ∈ geometricDeckOrbit a O 0 \ I
    rw [geometricDeckOrbit_zero]
    exact ⟨not_not.mp (fun offO => avoids e ⟨atOuter, offO⟩), fun onI => offM (inside onI)⟩
  · rintro e ⟨atMiddle, offI⟩
    change cutEdgePoint r e ∈ geometricDeckOrbit a O 0 \ I
    rw [geometricDeckOrbit_zero]
    exact ⟨outside atMiddle, offI⟩

set_option maxHeartbeats 4400000 in
private theorem preserving_cut_weights_le_strip
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {a : G} {S : Set (V × Schreier.Vertex a)} (p q : CutEdge v a S → EdgePosition) (g : G) (s : Bool)
    (finiteG : LocallyFinite (fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ (!s)))
    (finiteK : LocallyFinite (fun n : ℤ => periodicCutSide p ((g * a⁻¹) ^ n)⁻¹ s))
    (finiteL : {e : RegularCutEdge v a S | cutEdgePoint (q ∘ projectRegularCutEdge v a) e ∈
      closure (periodicCutSide q (g⁻¹ * a) (!s)) \ periodicCutSide q g s}.Finite)
    (finiteR : {e : RegularCutEdge v a S | cutEdgePoint (q ∘ projectRegularCutEdge v a) e ∈
      closure (periodicCutSide q g s) \ periodicCutSide q g⁻¹ (!s)}.Finite) :
    let k := g * a⁻¹
    let W (b : G) (j : Bool) := (fun x : V × Schreier.Vertex b => (fiberAtVertex v b x.1 x.2).val) ⁻¹'
      (v.mapTotalSheet (identityCosetToCoset b) '' ⋃ n : ℤ, periodicCutSide p (b ^ n)⁻¹ j)
    let r := q ∘ projectRegularCutEdge v a
    let L := {e : RegularCutEdge v a S |
      cutEdgePoint r e ∈ closure (periodicCutSide q (g⁻¹ * a) (!s)) \ periodicCutSide q g s}
    let R := {e : RegularCutEdge v a S |
      cutEdgePoint r e ∈ closure (periodicCutSide q g s) \ periodicCutSide q g⁻¹ (!s)}
    (crossingEdges (liftedGraph v g) (W g (!s))).ncard ≤ R.ncard ∧
      (crossingEdges (liftedGraph v k) (W k s)).ncard ≤ L.ncard := by
  let k := g * a⁻¹
  let u := g⁻¹ * a
  let E := RegularCutEdge v a S
  let r := q ∘ projectRegularCutEdge v a
  let W (b : G) (j : Bool) := (fun x : V × Schreier.Vertex b => (fiberAtVertex v b x.1 x.2).val) ⁻¹'
    (v.mapTotalSheet (identityCosetToCoset b) '' ⋃ n : ℤ, periodicCutSide p (b ^ n)⁻¹ j)
  let M := periodicCutSide q g s
  let L := {e : E | cutEdgePoint r e ∈ closure (periodicCutSide q u (!s)) \ M}
  let R := {e : E | cutEdgePoint r e ∈ closure M \ periodicCutSide q g⁻¹ (!s)}
  let support (b : G) (j : Bool) := {e : E | cutEdgePoint r e ∉ ⋃ n : ℤ, periodicCutSide q (b ^ n)⁻¹ j}
  let project (b : G) (e : E) := (cutEdgeCell v 1 (regularCutSide v a S) e).mapSheet
    (identityCosetToCoset b) (identityCosetToCoset_equivariant b)
  have imageSupport (b : G) (j : Bool)
      (finite : LocallyFinite (fun n : ℤ => periodicCutSide p (b ^ n)⁻¹ j)) :
      range (cutNormalType v b (W b j)).edge ⊆ project b '' support b j := by
    have eq := projected_periodicCutSide_vertexShore_eq p q b j
    change range (cutNormalType v b ((fun x : V × Schreier.Vertex b => (fiberAtVertex v b x.1 x.2).val) ⁻¹'
      (v.mapTotalSheet (identityCosetToCoset b) '' ⋃ n : ℤ, periodicCutSide p (b ^ n)⁻¹ j))).edge ⊆ _
    rw [eq]
    exact periodicCutSide_crossing_support dim q b j
      (locallyFinite_periodicCutSide_of_reposition dim p q (fun n => (b ^ n)⁻¹) j finite)
  have offAt {b : G} {j : Bool} {e : E} (h : e ∈ support b j) (n : ℤ) :
      cutEdgePoint r e ∉ periodicCutSide q (b ^ n)⁻¹ j :=
    fun on => h (mem_iUnion.mpr ⟨n, on⟩)
  have high : support g (!s) ⊆ R := by
    intro e he
    have prev := offAt he (-1)
    have next := offAt he 1
    rw [zpow_neg_one, inv_inv] at prev
    rw [zpow_one] at next
    refine ⟨?_, next⟩
    change cutEdgePoint r e ∈ closure (periodicCutSide q g s)
    rwa [closure_periodicCutSide_eq_compl_opposite dim q]
  let shift (n : ℤ) : E → E := translateRegularMidpointGraph v a S n
  have back (e : E) : shift 1 (shift (-1) e) = e := by
    change translateRegularMidpointGraph v a S 1 (translateRegularMidpointGraph v a S (-1) e) = e
    rw [← translateRegularMidpointGraph_apply_add, show (1 : ℤ) + (-1) = 0 by decide]
    apply Subtype.ext
    change (translateVertex (a ^ (0 : ℤ)) e.val.1, translateVertex (a ^ (0 : ℤ)) e.val.2) = e.val
    rw [zpow_zero, translateVertex_one, translateVertex_one]
  have low (e : E) (he : e ∈ support k s) : shift (-1) e ∈ L := by
    let z := cutEdgePoint r e
    let w := cutEdgePoint r (shift (-1) e)
    have move : w = v.mapTotalSheet (translateIdentity a⁻¹) z := by
      simpa only [zpow_neg_one] using
        cutEdgePoint_translate_regular r e (-1) (cutGeodesicTrace_lift_period_preimage v q (-1))
    have same (b : G) : w ∈ periodicCutSide q (b * a) s ↔ z ∈ periodicCutSide q b s := by
      rw [move]
      change (v.mapTotalSheet (translateIdentity (b * a)) ∘ v.mapTotalSheet (translateIdentity a⁻¹)) z ∈
        cutGeodesicSide v 1 r s ↔ v.mapTotalSheet (translateIdentity b) z ∈ cutGeodesicSide v 1 r s
      rw [← mapTotalSheet_deck_mul, mul_assoc, mul_inv_cancel, mul_one]
    have prev := offAt he (-1)
    rw [zpow_neg_one, inv_inv] at prev
    have offM : w ∉ M := by
      have eq : k * a = g := by dsimp [k]; group
      have misses : w ∉ periodicCutSide q (k * a) s := fun on => prev ((same k).mp on)
      simpa only [eq] using misses
    have next := offAt he 1
    rw [zpow_one] at next
    have offO : w ∉ periodicCutSide q u s := by
      rw [← periodicCutSide_zpow_mul dim q 1 u s, show a ^ (1 : ℤ) * u = k⁻¹ * a by
        dsimp [u, k]; rw [zpow_one]; group]
      exact fun on => next ((same k⁻¹).mp on)
    refine ⟨?_, offM⟩
    change w ∈ closure (periodicCutSide q u (!s))
    rwa [closure_periodicCutSide_eq_compl_opposite dim q, Bool.not_not]
  refine ⟨crossing_weight_le_of_supported finiteR (project g)
    ((imageSupport g (!s) finiteG).trans (image_mono high)), ?_⟩
  apply crossing_weight_le_of_supported finiteL (project k ∘ shift 1)
  intro c hc
  obtain ⟨e, he, rfl⟩ := imageSupport k s finiteK hc
  exact ⟨shift (-1) e, low e he, congrArg (project k) (back e)⟩

set_option maxHeartbeats 4600000 in
/-- Reposition the finite markers while preserving the strict side
inclusions of the period strip. The two projected cuts then account
for at most one reference period. -/
theorem normalized_preserving_cut_weight_sum_le
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ b : G, IsOfFinOrder b → b = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s) (preserving : P.positive ∈ N.middle.idealSide m (!s))
    (square : Disjoint A.trace N.squareTrace) (previous : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let k := g * a⁻¹
    ∃ (_ : AxisPoles m g) (_ : AxisPoles m k),
      let Wg := A.preservingVertexSide g (!s)
      let Wk := A.preservingVertexSide k s
      FiniteCut (liftedGraph v g) Wg ∧ FiniteCut (liftedGraph v k) Wk ∧
        (crossingEdges (liftedGraph v g) Wg).ncard + (crossingEdges (liftedGraph v k) Wk).ncard ≤
          (crossingEdges (liftedGraph v a) A.shore).ncard := by
  classical
  let g := N.deck
  let k := g * a⁻¹
  let u₀ := g⁻¹ * a
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨H, J, polesH, polesJ, closedG, _⟩ :=
    normalized_preserving_closed_orbit_sides tf one base loops dim δ hyp positions N preserving square previous
  obtain ⟨cutG, cutK⟩ := normalized_preserving_finite_cuts one base loops dim δ hyp positions N
    preserving square previous H J
  have apartG : Disjoint P.points (boundaryAction m δ hyp g '' P.points) :=
    P.translatedBy_points δ hyp g ▸ N.apart
  have apartK := (preserving_previous_crossing_data dim positions N preserving previous).1
  have sideAt (b : G) (j : Bool) (n : ℤ) :
      A.geometricSideOrbit b j n = periodicCutSide p (b ^ n)⁻¹ j := by
    change v.mapTotalSheet (translateIdentity (b ^ n)⁻¹) ⁻¹' cutGeodesicSide v 1 A.positions j = _
    rw [positions]
  have finiteG := A.locallyFinite_small_geometricSideOrbit P H ambient dim δ hyp
    (P.disjoint_of_disjoint_translate H δ hyp apartG) s polesH.1 polesH.2
  have finiteK := A.locallyFinite_small_geometricSideOrbit P J ambient dim δ hyp
    (P.disjoint_of_disjoint_translate J δ hyp apartK) (!s) polesJ.1 polesJ.2
  have sideOrbit (b : G) (j : Bool) :
      A.geometricSideOrbit b j = (fun n : ℤ => periodicCutSide p (b ^ n)⁻¹ j) := funext (sideAt b j)
  rw [sideOrbit] at finiteG finiteK
  obtain ⟨i, outsideU, outsideG, last, inside, outside⟩ :=
    exists_pulledBack_period_strip_of_normalized_crossing tf ambient oneEnd dim δ hyp positions N square previous
  have sign := preserving_period_strip_sign ambient dim A positions s i (closedG (-1) 1 (by decide)) inside
  subst i
  let D := CutEdge v a A.shore
  let _ : Finite D := A.finiteCut.finite_crossingEdges.to_subtype
  let _ := Fintype.ofFinite D
  let velocity (e : D) : ℝ := ((Fintype.equivFin D e).val : ℝ)
  have injective : Function.Injective velocity := by
    intro d e eq
    apply (Fintype.equivFin D).injective
    apply Fin.ext
    change ((Fintype.equivFin D d).val : ℝ) = ((Fintype.equivFin D e).val : ℝ) at eq
    exact_mod_cast eq
  obtain ⟨t, distinct, inner, outer, retainedLast, count, _⟩ :=
    (eventually_affineCutPositions_closedFragments_weight_length dim A.finiteCut p velocity injective
      u₀ g (!s) s outsideU outsideG last inside outside).exists
  let q := affineCutPositions p velocity t
  have outer' : closure (periodicCutSide q g s) ⊆ periodicCutSide q u₀ (!s) := by
    simpa only [geometricDeckOrbit_zero] using outer
  obtain ⟨finiteL, finiteR⟩ := finite_period_piece_markers dim A.finiteCut q distinct u₀ g (!s) s
    outsideU retainedLast (subset_closure.trans inner) outer'
  rw [periodicCutSide_inner_mul_inv] at finiteR
  obtain ⟨boundG, boundK⟩ := preserving_cut_weights_le_strip dim p q g s finiteG
    (by simpa only [Bool.not_not] using finiteK) finiteL finiteR
  let projected (b : G) (j : Bool) :=
    (fun x : V × Schreier.Vertex b => (fiberAtVertex v b x.1 x.2).val) ⁻¹'
      (v.mapTotalSheet (identityCosetToCoset b) '' ⋃ n : ℤ, periodicCutSide p (b ^ n)⁻¹ j)
  have W (b : G) (j : Bool) : A.preservingVertexSide b j = projected b j := by
    unfold LocallyShortestAxis.preservingVertexSide projected
    rw [sideOrbit]
  change (crossingEdges (liftedGraph v g) (projected g (!s))).ncard ≤ _ at boundG
  change (crossingEdges (liftedGraph v k) (projected k s)).ncard ≤ _ at boundK
  rw [← W g (!s)] at boundG
  rw [← W k s] at boundK
  change
    {e : RegularCutEdge v a A.shore | cutEdgePoint (q ∘ projectRegularCutEdge v a) e ∈
      closure (geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) (!s)) 0) \ periodicCutSide q g s}.ncard +
    {e : RegularCutEdge v a A.shore | cutEdgePoint (q ∘ projectRegularCutEdge v a) e ∈
      closure (periodicCutSide q g s) \ geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) (!s)) 1}.ncard =
      (crossingEdges (liftedGraph v a) A.shore).ncard at count
  rw [geometricDeckOrbit_zero, periodicCutSide_inner_mul_inv] at count
  exact ⟨H, J, cutG, cutK, (Nat.add_le_add boundG boundK).trans ((add_comm _ _).trans count).le⟩

end

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.normalized_preserving_cut_weight_sum_le
