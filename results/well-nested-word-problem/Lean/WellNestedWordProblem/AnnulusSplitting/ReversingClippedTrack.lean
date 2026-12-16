import WellNestedWordProblem.AnnulusSplitting.GeometricPatternCut
import WellNestedWordProblem.AnnulusSplitting.ReversingGeometricPattern
import WellNestedWordProblem.AnnulusSplitting.ReversingPeriodicCut
import WellNestedWordProblem.AnnulusSplitting.OneSidedTrack
import WellNestedWordProblem.AnnulusSplitting.ClippedEdgeSupport

/-! The compact fragments of a reversing crossing supply a connected
noncoorientable normal pattern with its crossing-edge support. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Classification

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingClippedTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

/-- The two consecutive boundary pieces of the square cover have the
same image in the original cyclic cover. -/
theorem image_reversing_geometricDeckOrbit_boundary_eq_image_initial_fragment
    (g : G) (O : Set Cover) :
    let π₂ := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
    let π₁ := v.mapTotalSheet (identityCosetToCoset g)
    let f := v.mapTotalSheet (powerCosetToCoset g 2)
    let S := geometricDeckOrbit g O
    f '' (π₂ '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)) =
      π₁ '' clippedShoreBoundary S 0 := by
  let π₂ := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
  let π₁ := v.mapTotalSheet (identityCosetToCoset g)
  let f := v.mapTotalSheet (powerCosetToCoset g 2)
  let S := geometricDeckOrbit g O
  let d := regularDeckHomeomorph v g
  let K₀ := clippedShoreBoundary S 0
  let K₁ := clippedShoreBoundary S 1
  have factor : f ∘ π₂ = π₁ := by
    funext z
    obtain ⟨p, t⟩ := z
    induction t using Quotient.inductionOn
    rfl
  have same (z : Cover) : π₁ (d z) = π₁ z := by
    have move := identityCosetToCoset_translate_zpow g 1 z.2
    rw [zpow_one] at move
    exact congrArg (fun t => (⟨z.1, t⟩ : CosetCover v g)) move
  have shift (i : ℤ) (x : Cover) : d x ∈ S (i + 1) ↔ x ∈ S i := by
    change regularDeckHomeomorph v g x ∈ S (i + 1) ↔ _
    rw [regularDeckHomeomorph_apply]
    simpa only [zpow_one] using geometricDeckOrbit_shift g O i 1 x
  have move (x : Cover) : d x ∈ K₁ ↔ x ∈ K₀ := by
    simpa only [zero_add] using clippedShoreBoundary_move S d shift 0 x
  change f '' (π₂ '' (K₀ ∪ K₁)) = π₁ '' K₀
  rw [image_image]
  change (f ∘ π₂) '' (K₀ ∪ K₁) = _
  rw [factor]
  ext x
  constructor
  · rintro ⟨z, first | second, rfl⟩
    · exact ⟨z, first, rfl⟩
    · obtain ⟨y, rfl⟩ := d.surjective z
      exact ⟨y, (move y).mp second, (same y).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, Or.inl hz, rfl⟩

/-- The orbit image identity for the side of a locally shortest cut. -/
theorem LocallyShortestAxis.image_reversing_clipped_boundary_eq_image_initial_fragment {a : G}
    (A : LocallyShortestAxis v a) (g : G) (s : Bool) :
    let π₂ := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
    let π₁ := v.mapTotalSheet (identityCosetToCoset g)
    let f := v.mapTotalSheet (powerCosetToCoset g 2)
    let S := A.geometricSideOrbit g s
    f '' (π₂ '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)) =
      π₁ '' clippedShoreBoundary S 0 :=
  image_reversing_geometricDeckOrbit_boundary_eq_image_initial_fragment g (A.side s)

set_option maxHeartbeats 2600000 in
/-- The parity cut on the square cover gives a one-sided normal
pattern supported by the actual positioned fragment. Local length
minimality of the positions is not needed. -/
theorem exists_noncoorientable_pattern_on_clipped_positioned_cut
    [SimplyConnectedSpace (RegularCover v)]
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (noThree : ∀ b : G, Function.Injective (fun n : ℤ => b ^ n) → ¬ ThreeRelativeEnds m b)
    {a g : G} {S : Set (V × Geometry.Schreier.Vertex a)} (r : RegularCutEdge v a S → EdgePosition)
    (H : AxisPoles m g) (s : Bool) [Infinite (V × Geometry.Schreier.Vertex (g ^ 2))]
    (thresholds : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ geometricDeckOrbit g (cutGeodesicSide v 1 r s) (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ geometricDeckOrbit g (cutGeodesicSide v 1 r s) (2 * n + 1) ↔ n ≤ o))
    (compact : IsCompact (clippedShoreBoundary (geometricDeckOrbit g (cutGeodesicSide v 1 r s)) 0)) :
    let K₀ := clippedShoreBoundary (geometricDeckOrbit g (cutGeodesicSide v 1 r s)) 0
    ∃ (U : Set (V × Geometry.Schreier.Vertex (g ^ 2)))
      (n : ℕ) (p : NormalType (LiftIncidence v (Geometry.Schreier.Vertex g)) (Fin n)),
      FiniteCut (liftedGraph v (g ^ 2)) U ∧
      p.Noncoorientable ∧ Function.Injective p.edge ∧ p.arcGraph.Preconnected ∧
      n ≤ {e : RegularCutEdge v a S |
        cutEdgePoint r e ∈ K₀}.ncard ∧
      range p.edge ⊆
        (fun e : RegularCutEdge v a S =>
          (cutEdgeCell v 1 (regularCutSide v a S) e).mapSheet
            (identityCosetToCoset g) (identityCosetToCoset_equivariant g)) ''
          {e | cutEdgePoint r e ∈ K₀} ∧
      ∀ i, ∃ (e : CutEdge v (g ^ 2) U) (t : unitInterval),
        p.edge i = (LiftedCell.sheetIncidenceCover (powerCosetToCoset g 2)
          (powerCosetToCoset_equivariant g 2) v).edge (cutEdgeCell v (g ^ 2) U e) ∧
        v.mapTotalSheet (powerCosetToCoset g 2) (liftedEdgePoint v (g ^ 2) e.property.1 t) ∈
          v.mapTotalSheet (identityCosetToCoset g) '' K₀ := by
  let _ : SimplyConnectedSpace Cover := identityCover_simplyConnected v
  have joined := liftedGraph_preconnected v (g ^ 2) m base loops
  let O := cutGeodesicSide v 1 r s
  obtain ⟨U, cut, swapped, within, outside, support⟩ := exists_tight_cut_supported_by_positioned_alternation
    r s dim joined thresholds compact
  let polesSquare := H.positivePower (by decide : (2 : ℕ) ≠ 0)
  have regular := regularMidpointGraph_preconnected_of_at_most_two_relative_ends v m (g ^ 2)
    base loops oneEnd (fun _ positive => noThree _ (polesSquare.positivePower positive.ne').live)
    cut within outside
  obtain ⟨n, p, noncoorientable, injective, connected, origins⟩ :=
    exists_noncoorientable_normalType_with_support_of_exchanged_cut v g swapped cut joined regular
  let K₀ := clippedShoreBoundary (geometricDeckOrbit g O) 0
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let f := v.mapTotalSheet (powerCosetToCoset g 2)
  have supported (i : Fin n) : ∃ (e : CutEdge v (g ^ 2) U) (t : unitInterval),
      p.edge i = (LiftedCell.sheetIncidenceCover (powerCosetToCoset g 2)
        (powerCosetToCoset_equivariant g 2) v).edge (cutEdgeCell v (g ^ 2) U e) ∧
      f (liftedEdgePoint v (g ^ 2) e.property.1 t) ∈ π '' K₀ := by
    obtain ⟨e, marker⟩ := origins i
    obtain ⟨r, hit⟩ := support e.property.1 (fun same => e.property.2.2 (same.mp e.property.2.1))
    refine ⟨e, r, marker, ?_⟩
    have image := mem_image_of_mem f hit
    rw [image_reversing_geometricDeckOrbit_boundary_eq_image_initial_fragment g O] at image
    exact image
  let picked := {e : RegularCutEdge v a S | cutEdgePoint r e ∈ K₀}
  let project (e : RegularCutEdge v a S) :=
    (cutEdgeCell v 1 (regularCutSide v a S) e).mapSheet (identityCosetToCoset g)
      (identityCosetToCoset_equivariant g)
  have covered : range p.edge ⊆ project '' picked := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨e, t, marker, z, atFragment, maps⟩ := supported i
    have onTrace := atFragment.1
    change z ∈ closure (geometricDeckOrbit g O 0) \ geometricDeckOrbit g O 0 at onTrace
    rw [geometricDeckOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace r dim] at onTrace
    have atEdge : π z ∈ range ((p.edge i).realization (by decide)) := by
      rw [maps, marker]
      let c := cutEdgeCell v (g ^ 2) U e
      let q := graphEdgeParameter v (g ^ 2) e.property.1 t
      change f (liftedEdgePoint v (g ^ 2) e.property.1 t) ∈
        range ((c.mapSheet (powerCosetToCoset g 2) (powerCosetToCoset_equivariant g 2)).realization (by decide))
      have eq : c.realization (by decide) q = liftedEdgePoint v (g ^ 2) e.property.1 t :=
        liftedEdgePoint_eq_realization v (g ^ 2) e.property.1 t
      exact ⟨q, (v.mapTotalSheet_realization (powerCosetToCoset g 2) (powerCosetToCoset_equivariant g 2)
        c (by decide) q).symm.trans (congrArg f eq)⟩
    obtain ⟨d, point, cell⟩ := exists_cutEdgePoint_of_projected_trace_in_edge r
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g) onTrace atEdge
    exact ⟨d, by change cutEdgePoint r d ∈ K₀; rwa [point], cell⟩
  have finite : picked.Finite := finite_cutEdges_with_point_in_compact r compact
  refine ⟨U, n, p, cut, noncoorientable, injective, connected, ?_, covered, supported⟩
  calc
    n = (range p.edge).ncard := by rw [Set.ncard_range_of_injective injective, Nat.card_fin]
    _ ≤ (project '' picked).ncard := Set.ncard_le_ncard covered (finite.image project)
    _ ≤ picked.ncard := Set.ncard_image_le finite

set_option maxHeartbeats 2600000 in
/-- In surface type, a reversing crossing with a disjoint square
provides a connected one-sided normal pattern in the crossing
element's cyclic cover. Each marker lies over an edge meeting the
projection of the compact middle fragment. The parity thresholds
identify the chosen shores, and each marker has an actual cut point
in the fragment projecting to its edge. -/
theorem exists_noncoorientable_pattern_with_markers_in_reversing_fragment
    [SimplyConnectedSpace (RegularCover v)]
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (noThree : ∀ b : G, Function.Injective (fun n : ℤ => b ^ n) → ¬ ThreeRelativeEnds m b) {a g : G}
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (t : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m t)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m t) :
    ∃ (s : Bool) (U : Set (V × Geometry.Schreier.Vertex (g ^ 2)))
      (n : ℕ) (p : NormalType (LiftIncidence v (Geometry.Schreier.Vertex g)) (Fin n)),
      (∀ x : Cover, ∃ e o : ℤ,
        (∀ n, x ∈ A.geometricSideOrbit g s (2 * n) ↔ n ≤ e) ∧
        (∀ n, x ∈ A.geometricSideOrbit g s (2 * n + 1) ↔ n ≤ o)) ∧
      IsCompact (clippedShoreBoundary (A.geometricSideOrbit g s) 0) ∧
      FiniteCut (liftedGraph v (g ^ 2)) U ∧
      p.Noncoorientable ∧ Function.Injective p.edge ∧ p.arcGraph.Preconnected ∧
      n ≤ {e : RegularCutEdge v a A.shore |
        cutEdgePoint A.positions e ∈ clippedShoreBoundary (A.geometricSideOrbit g s) 0}.ncard ∧
      range p.edge ⊆
        (fun e : RegularCutEdge v a A.shore =>
          (cutEdgeCell v 1 (regularCutSide v a A.shore) e).mapSheet
            (identityCosetToCoset g) (identityCosetToCoset_equivariant g)) ''
          {e | cutEdgePoint A.positions e ∈ clippedShoreBoundary (A.geometricSideOrbit g s) 0} ∧
      ∀ i, ∃ (e : CutEdge v (g ^ 2) U) (r : unitInterval),
        p.edge i = (LiftedCell.sheetIncidenceCover (powerCosetToCoset g 2)
          (powerCosetToCoset_equivariant g 2) v).edge (cutEdgeCell v (g ^ 2) U e) ∧
        v.mapTotalSheet (powerCosetToCoset g 2) (liftedEdgePoint v (g ^ 2) e.property.1 r) ∈
          v.mapTotalSheet (identityCosetToCoset g) '' clippedShoreBoundary (A.geometricSideOrbit g s) 0 := by
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨W, cutW⟩ := exists_squareCover_finiteCut_of_reversing_crossing ambient oneEnd dim δ hyp
    A P H apart meet square t forward backward
  let _ : Infinite W := cutW.leftInfinite.to_subtype
  let _ : Infinite (V × Geometry.Schreier.Vertex (g ^ 2)) :=
    Infinite.of_injective (fun x : W => x.val) Subtype.val_injective
  obtain ⟨s, thresholds, compact⟩ :=
    exists_geometric_alternation_of_reversing_crossing ambient oneEnd dim δ hyp A P H apart meet square t forward backward
  obtain ⟨U, n, p, cut, noncoorientable, injective, connected, count, covered, supported⟩ :=
    exists_noncoorientable_pattern_on_clipped_positioned_cut
      base loops oneEnd dim noThree A.positions H s thresholds compact
  exact ⟨s, U, n, p, thresholds, compact, cut, noncoorientable, injective, connected, count, covered, supported⟩

/-- In surface type, a reversing crossing with a disjoint square
provides a connected one-sided normal pattern in the crossing
element's cyclic cover. Each marker lies over an edge meeting the
projection of the compact middle fragment. -/
theorem exists_noncoorientable_pattern_supported_by_reversing_fragment
    [SimplyConnectedSpace (RegularCover v)]
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (noThree : ∀ b : G, Function.Injective (fun n : ℤ => b ^ n) → ¬ ThreeRelativeEnds m b) {a g : G}
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (t : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m t)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m t) :
    ∃ (s : Bool) (U : Set (V × Geometry.Schreier.Vertex (g ^ 2)))
      (n : ℕ) (p : NormalType (LiftIncidence v (Geometry.Schreier.Vertex g)) (Fin n)),
      FiniteCut (liftedGraph v (g ^ 2)) U ∧
      p.Noncoorientable ∧ Function.Injective p.edge ∧ p.arcGraph.Preconnected ∧
      n ≤ {e : RegularCutEdge v a A.shore |
        cutEdgePoint A.positions e ∈ clippedShoreBoundary (A.geometricSideOrbit g s) 0}.ncard ∧
      ∀ i, ∃ (e : CutEdge v (g ^ 2) U) (r : unitInterval),
        p.edge i = (LiftedCell.sheetIncidenceCover (powerCosetToCoset g 2)
          (powerCosetToCoset_equivariant g 2) v).edge (cutEdgeCell v (g ^ 2) U e) ∧
        v.mapTotalSheet (powerCosetToCoset g 2) (liftedEdgePoint v (g ^ 2) e.property.1 r) ∈
          v.mapTotalSheet (identityCosetToCoset g) '' clippedShoreBoundary (A.geometricSideOrbit g s) 0 := by
  obtain ⟨s, U, n, q, _, _, cut, noncoorientable, injective, connected, weight, _, support⟩ :=
    exists_noncoorientable_pattern_with_markers_in_reversing_fragment
      base loops oneEnd dim δ hyp noThree A P H apart meet square t forward backward
  exact ⟨s, U, n, q, cut, noncoorientable, injective, connected, weight, support⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_pattern_supported_by_reversing_fragment

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_pattern_with_markers_in_reversing_fragment

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_pattern_on_clipped_positioned_cut
