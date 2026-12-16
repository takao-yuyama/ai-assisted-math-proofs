import WellNestedWordProblem.AnnulusSplitting.NormalizedPerturbedPeriod
import WellNestedWordProblem.AnnulusSplitting.PerturbedAlternatingOrbit
import WellNestedWordProblem.AnnulusSplitting.ReversingGeometricPattern

/-! For a good reversing crossing, the perturbed corner belongs to
the actual upper strip fragment and its alternating boundary. -/

namespace WellNestedWordProblem.Classification

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary
open scoped Topology

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedPerturbedCorners {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

set_option maxHeartbeats 2200000 in
/-- The open side containing the square trace is the decreasing sign
of the alternating orbit. Its fragment is compact and the square
cover has infinitely many vertices. -/
theorem reversing_geometricOrbit_data_of_square_side
    [SimplyConnectedSpace (RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (hits : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    {j s : Bool} (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m j)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m j)
    (squareInside : v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace ⊆ A.side s) :
    (∀ n : ℤ, closure (A.geometricSideOrbit g s (n + 2)) ⊆ A.geometricSideOrbit g s n) ∧
      (∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ A.geometricSideOrbit g s (2 * n) ↔ n ≤ e) ∧
        (∀ n, x ∈ A.geometricSideOrbit g s (2 * n + 1) ↔ n ≤ o)) ∧
      IsCompact (clippedShoreBoundary (A.geometricSideOrbit g s) 0) ∧
      Infinite (V × Schreier.Vertex (g ^ 2)) := by
  obtain ⟨t, last, compact⟩ := exists_geometric_alternation_of_reversing_crossing ambient oneEnd dim δ hyp
    A P H apart hits square j forward backward
  have nested := A.closure_geometricSideOrbit_nested_of_disjoint_square t dim square last
  let f := regularDeckHomeomorph v (g ^ (2 : ℤ))
  let x := cutEdgePoint A.positions A.edge
  have hx : x ∈ A.trace := cutEdgePoint_mem_trace A.positions A.edge
  have hit : f x ∈ v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace := by
    change f.symm (f x) ∈ A.trace
    rwa [f.symm_apply_apply]
  have onBoundary : f x ∈ closure (A.geometricSideOrbit g t 2) \ A.geometricSideOrbit g t 2 := by
    rw [A.closure_geometricSideOrbit_sdiff_eq_image_trace g t dim 2]
    exact mem_image_of_mem f hx
  have onT : f x ∈ A.side t := by
    have one := nested 0
    rw [zero_add, A.geometricSideOrbit_zero] at one
    exact one onBoundary.1
  have onS : f x ∈ A.side s := squareInside hit
  have same : t = s := by
    cases t <;> cases s
    · rfl
    · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions) onS onT).elim
    · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions) onT onS).elim
    · rfl
  subst t
  obtain ⟨W, cutW⟩ := exists_squareCover_finiteCut_of_reversing_crossing
    ambient oneEnd dim δ hyp A P H apart hits square j forward backward
  let _ : Infinite W := cutW.leftInfinite.to_subtype
  exact ⟨nested, last, compact, Infinite.of_injective (fun x : W => x.val) Subtype.val_injective⟩

set_option maxHeartbeats 2200000 in
/-- The sign used for the intermediate side of a good reversing
crossing is the decreasing sign of the alternating orbit. -/
theorem normalized_reversing_periodicCutSide_data
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let orbit := fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ s
    (∀ n : ℤ, closure (orbit (n + 2)) ⊆ orbit n) ∧
    (∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ orbit (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ orbit (2 * n + 1) ↔ n ≤ o)) ∧
    IsCompact (clippedShoreBoundary orbit 0) ∧
    Infinite (V × Schreier.Vertex (g ^ 2)) ∧ Nonempty (AxisPoles m g) := by
  let g := N.deck
  let α := boundaryAction m δ hyp
  have apart : Disjoint P.points (α g '' P.points) :=
    (P.translatedBy_points δ hyp g) ▸ N.apart
  obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf apart
  have hits : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty := N.trace_eq ▸ N.meets
  have squarePower : g ^ (2 : ℤ) = g ^ (2 : ℕ) := zpow_natCast g 2
  have square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace) := by
    rw [squarePower]
    exact squareDisjoint
  have squareInside : v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace ⊆ A.side s := by
    rw [squarePower]
    exact (good_crossing_squares_in_opposite_geodesic_sides tf ambient dim δ hyp positions N
      squareDisjoint previousDisjoint).1
  obtain ⟨nested, last, compact, infinite⟩ := reversing_geometricOrbit_data_of_square_side ambient oneEnd dim δ hyp
    A P H apart hits square N.forward (N.backward_of_middle_side reverse) squareInside
  have aligned : A.geometricSideOrbit g s = fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ s := by
    funext n
    change v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' cutGeodesicSide v 1 A.positions s = _
    rw [positions]
  rw [aligned] at nested last compact
  exact ⟨nested, last, compact, infinite, ⟨H⟩⟩

/-- The signed parity thresholds used for the upper perturbed corner. -/
theorem normalized_reversing_periodicCutSide_thresholds
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let g := N.deck
    let orbit := fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ s
    (∀ n : ℤ, closure (orbit (n + 2)) ⊆ orbit n) ∧
    (∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ orbit (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ orbit (2 * n + 1) ↔ n ≤ o)) := by
  obtain ⟨nested, last, _, _, _⟩ := normalized_reversing_periodicCutSide_data
    tf ambient oneEnd dim δ hyp positions N reverse squareDisjoint previousDisjoint
  exact ⟨nested, last⟩

set_option maxHeartbeats 2300000 in
/-- After orbit-preserving perturbation, each crossing against the
intermediate boundary is in the actual upper fragment, and meets the
two adjacent clipped pieces there. -/
theorem eventually_affineCutPositions_normalized_reversing_clipped_corners
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (velocity : CutEdge v a A.shore → ℝ) (injective : Function.Injective velocity) :
    let g := N.deck
    let U := regularCutSide v a A.shore
    let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    (∀ z : Cover, ∃ last : ℤ, ∀ n,
        z ∈ geometricDeckOrbit a (periodicCutSide p (g⁻¹ * a) s) n ↔ n ≤ last) ∧
      closure (geometricDeckOrbit a (periodicCutSide p (g⁻¹ * a) s) 1) ⊆ periodicCutSide p g s ∧
      closure (periodicCutSide p g s) ⊆ geometricDeckOrbit a (periodicCutSide p (g⁻¹ * a) s) 0 ∧
      ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
        let q := affineCutPositions p velocity t
        let r := q ∘ projectRegularCutEdge v a
        let orbit := fun n : ℤ => periodicCutSide q (g ^ n)⁻¹ s
        let I := geometricDeckOrbit a (periodicCutSide q (g⁻¹ * a) s) 1
        let M := periodicCutSide q g s
        (∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ orbit (2 * n) ↔ n ≤ e) ∧
          (∀ n, x ∈ orbit (2 * n + 1) ↔ n ≤ o)) ∧
        clippedShoreBoundary orbit 0 = cutGeodesicTrace v 1 r ∩ (closure M \ I) ∧
        ∀ f : CoverCell v 1 3, cutFaceChordsCross v 1 r (r ∘ E) f →
          ∃ z, z ∈ clippedShoreBoundary orbit (-1) ∩ clippedShoreBoundary orbit 0 ∧
            z ∈ range (f.realization (by decide)) := by
  let g := N.deck
  let u := g⁻¹ * a
  obtain ⟨i, _, _, threshold, inside, outside⟩ :=
    exists_pulledBack_period_strip_of_normalized_crossing tf ambient oneEnd dim δ hyp
      positions N squareDisjoint previousDisjoint
  obtain ⟨oldNested, oldLast⟩ :=
    normalized_reversing_periodicCutSide_thresholds tf ambient oneEnd dim δ hyp positions N
      reverse squareDisjoint previousDisjoint
  have innerSide (q : CutEdge v a A.shore → EdgePosition) (j : Bool) :
      geometricDeckOrbit a (periodicCutSide q u j) 1 = periodicCutSide q g⁻¹ j := by
    rw [geometricDeckOrbit_periodicCutSide, zpow_one]
    change periodicCutSide q ((g⁻¹ * a) * a⁻¹) j = _
    rw [mul_assoc, mul_inv_cancel, mul_one]
  have first : closure (periodicCutSide p g⁻¹ i) ⊆ periodicCutSide p g s := by
    rw [← innerSide p i]
    exact inside
  have second : closure (periodicCutSide p g⁻¹ s) ⊆ periodicCutSide p g s := by
    have before := oldNested (-1)
    have time : (-1 : ℤ) + 2 = 1 := by norm_num
    simpa only [time, zpow_one, zpow_neg_one, inv_inv] using before
  have proper : periodicCutSide p g s ≠ univ := by
    let f := regularDeckHomeomorph v g
    let r := p ∘ projectRegularCutEdge v a
    let x := cutEdgePoint r A.edge
    intro full
    have hit : f.symm x ∈ periodicCutSide p g s := full.symm ▸ mem_univ _
    change f (f.symm x) ∈ cutGeodesicSide v 1 r s at hit
    rw [f.apply_symm_apply] at hit
    exact cutGeodesicSide_subset_compl v 1 r s hit (cutEdgePoint_mem_trace r A.edge)
  have sign := periodicCutSide_sign_eq_of_closed_sides_subset dim p g⁻¹ proper first second
  subst i
  refine ⟨threshold, inside, outside, ?_⟩
  filter_upwards [eventually_affineCutPositions_preserve_deck_nesting dim A.finiteCut p velocity injective]
    with t ⟨_, preserves⟩
  let q := affineCutPositions p velocity t
  obtain ⟨nested, last⟩ :=
    periodicCutSide_alternating_thresholds_of_preserved_nesting dim g s preserves oldNested oldLast
  refine ⟨last, ?_, fun f cross => ?_⟩
  · dsimp only [clippedShoreBoundary]
    rw [zero_sub, zero_add, zpow_zero, inv_one, periodicCutSide_one,
      closure_cutGeodesicSide_sdiff_eq_trace _ dim s, zpow_neg_one, inv_inv, zpow_one, innerSide]
  · obtain ⟨z, pieces, inFace, _⟩ := periodicCutSide_previous_cross_has_clipped_corner dim q g s nested cross
    exact ⟨z, pieces, inFace⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.normalized_reversing_periodicCutSide_thresholds
#print axioms WellNestedWordProblem.Classification.eventually_affineCutPositions_normalized_reversing_clipped_corners

#print axioms WellNestedWordProblem.Classification.reversing_geometricOrbit_data_of_square_side
#print axioms WellNestedWordProblem.Classification.normalized_reversing_periodicCutSide_data
