import WNAlternatingOpenStrips
import WellNestedWordProblem.AnnulusSplitting.GeometricSideOrbit

/-! These geometric facts place the interlaced open shores and their
clipped boundaries in the regular cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeometricAlternation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

/-- The regular deck action as a homeomorphism on the coset model. -/
def regularDeckHomeomorph (v : Voltage K G) (g : G) :
    CosetCover v (1 : G) ≃ₜ CosetCover v (1 : G) where
  toFun := v.mapTotalSheet (translateIdentity g)
  invFun := v.mapTotalSheet (translateIdentity g⁻¹)
  left_inv x := congrArg (fun t => (⟨x.1, t⟩ : CosetCover v (1 : G))) ((identityDeckSheet g).left_inv x.2)
  right_inv x := congrArg (fun t => (⟨x.1, t⟩ : CosetCover v (1 : G))) ((identityDeckSheet g).right_inv x.2)
  continuous_toFun := continuous_mapTotalSheet_deck (v := v) g
  continuous_invFun := continuous_mapTotalSheet_deck (v := v) g⁻¹

theorem regularDeckHomeomorph_apply (g : G) (x : Cover) :
    regularDeckHomeomorph v g x = v.mapTotalSheet (translateIdentity g) x := rfl

/-- The boundary of either open side is exactly the positioned
geodesic trace. -/
theorem closure_cutGeodesicSide_sdiff_eq_trace {a : G} {U : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a U → EdgePosition) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) :
    closure (cutGeodesicSide v a p i) \ cutGeodesicSide v a p i = cutGeodesicTrace v a p := by
  rw [closure_cutGeodesicSide_eq_compl_opposite p dim,
    compl_cutGeodesicSide_eq_trace_union p dim, Bool.not_not]
  ext z
  constructor
  · rintro ⟨inside | inside, off⟩
    · exact inside
    · exact (off inside).elim
  · intro onTrace
    exact ⟨Or.inl onTrace, fun onSide => cutGeodesicSide_subset_compl v a p i onSide onTrace⟩

section Axis

variable {T : Type} {ev : T → G} {m : Marking ev} {a b c : G}
variable (A : LocallyShortestAxis v a)

theorem LocallyShortestAxis.isOpen_geometricSideOrbit (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (n : ℤ) : IsOpen (A.geometricSideOrbit g i n) :=
  (isOpen_cutGeodesicSide v 1 A.positions dim i).preimage (continuous_mapTotalSheet_deck (g ^ n)⁻¹)

theorem LocallyShortestAxis.image_geometricSideOrbit_deck (g : G) (i : Bool) (j k : ℤ) :
    regularDeckHomeomorph v (g ^ k) '' A.geometricSideOrbit g i j = A.geometricSideOrbit g i (j + k) := by
  ext z
  obtain ⟨x, rfl⟩ := (regularDeckHomeomorph v (g ^ k)).surjective z
  rw [(regularDeckHomeomorph v (g ^ k)).injective.mem_set_image]
  exact (A.geometricSideOrbit_shift g i j k x).symm

theorem LocallyShortestAxis.closure_geometricSideOrbit_sdiff_eq_image_trace (g : G) (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (n : ℤ) :
    closure (A.geometricSideOrbit g i n) \ A.geometricSideOrbit g i n =
      regularDeckHomeomorph v (g ^ n) '' A.trace := by
  let f := regularDeckHomeomorph v (g ^ n)
  have side : f '' A.side i = A.geometricSideOrbit g i n := by
    simpa only [A.geometricSideOrbit_zero, zero_add] using A.image_geometricSideOrbit_deck g i 0 n
  have closed : f '' closure (A.side i) = closure (A.geometricSideOrbit g i n) := by
    rw [f.image_closure, side]
  ext z
  obtain ⟨x, rfl⟩ := f.surjective z
  change f x ∈ closure (A.geometricSideOrbit g i n) \ A.geometricSideOrbit g i n ↔ f x ∈ f '' A.trace
  rw [mem_sdiff, ← closed, ← side, f.injective.mem_set_image, f.injective.mem_set_image,
    f.injective.mem_set_image]
  change x ∈ closure (A.side i) \ A.side i ↔ x ∈ A.trace
  rw [closure_cutGeodesicSide_sdiff_eq_trace A.positions dim]

set_option maxHeartbeats 900000 in
/-- If the square translate is disjoint and the translating poles
separate the two sides, each parity sequence of geometric shores has
a last index at every point. -/
theorem LocallyShortestAxis.geometricSideOrbit_thresholds_of_disjoint_square
    (P : AxisPoles m a) {g : G} (H : AxisPoles m g)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (i : Bool) (positive : H.positive ∈ A.idealSide m i) (negative : H.negative ∈ A.idealSide m (!i))
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace)) :
    ∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o) := by
  let H₂ := H.positivePower (by decide : (2 : ℕ) ≠ 0)
  have powTwo : g ^ (2 : ℤ) = g ^ (2 : ℕ) := zpow_natCast g 2
  rw [powTwo] at square
  have thresholds := A.geometricSideOrbit_last_of_disjoint_translate P H₂ ambient dim δ hyp apart i positive
    negative square
  have evenIndex (n : ℤ) : A.geometricSideOrbit g i (2 * n) = A.geometricSideOrbit (g ^ 2) i n :=
    congrArg (fun h : G => v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.side i)
      (show g ^ ((2 : ℤ) * n) = (g ^ (2 : ℕ)) ^ n by rw [zpow_mul, powTwo])
  intro x
  let y := (regularDeckHomeomorph v g).symm x
  have back : v.mapTotalSheet (translateIdentity (g ^ (1 : ℤ))) y = x := by
    rw [zpow_one, ← regularDeckHomeomorph_apply]
    exact (regularDeckHomeomorph v g).apply_symm_apply x
  obtain ⟨e, even⟩ := thresholds x
  obtain ⟨o, odd⟩ := thresholds y
  refine ⟨e, o, fun n => (evenIndex n).symm ▸ even n, fun n => ?_⟩
  have move := A.geometricSideOrbit_shift g i (2 * n) 1 y
  rw [back, evenIndex] at move
  exact move.trans (odd n)

set_option maxHeartbeats 900000 in
/-- Disjointness at distance two places the closed later shore inside
the open earlier shore for each of the two parity sequences. -/
theorem LocallyShortestAxis.closure_geometricSideOrbit_nested_of_disjoint_square {g : G} (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o)) :
    ∀ n : ℤ, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n := by
  let S := A.geometricSideOrbit g i
  have inside : S 2 ⊆ S 0 := by
    intro x hx
    obtain ⟨e, _, even, _⟩ := last x
    have lower : (1 : ℤ) ≤ e := (even 1).mp hx
    exact (even 0).mpr (zero_le_one.trans lower)
  have nestedZero : closure (S 2) ⊆ S 0 := by
    intro x hx
    by_contra off
    have boundaryA : x ∈ closure (S 0) \ S 0 := ⟨closure_mono inside hx, off⟩
    change x ∈ closure (A.geometricSideOrbit g i 0) \ A.geometricSideOrbit g i 0 at boundaryA
    rw [A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim] at boundaryA
    have boundaryB : x ∈ closure (S 2) \ S 2 := ⟨hx, fun h => off (inside h)⟩
    change x ∈ closure (A.geometricSideOrbit g i 2) \ A.geometricSideOrbit g i 2 at boundaryB
    rw [A.closure_geometricSideOrbit_sdiff_eq_image_trace g i dim] at boundaryB
    obtain ⟨y, hy, rfl⟩ := boundaryB
    have transported : (regularDeckHomeomorph v (g ^ (2 : ℤ))).symm
        (regularDeckHomeomorph v (g ^ (2 : ℤ)) y) ∈ A.trace := by
      simpa only [Homeomorph.symm_apply_apply] using hy
    exact Set.disjoint_left.mp square boundaryA transported
  intro n
  let f := regularDeckHomeomorph v (g ^ n)
  have earlier : f '' S 0 = S n := by
    simpa only [zero_add] using A.image_geometricSideOrbit_deck g i 0 n
  have later : f '' S 2 = S (n + 2) := by
    simpa only [add_comm (2 : ℤ) n] using A.image_geometricSideOrbit_deck g i 2 n
  change closure (S (n + 2)) ⊆ S n
  rw [← later, ← earlier, ← f.image_closure]
  exact image_mono nestedZero

/-- At an intersection with the first translate, both clipped pieces
survive and the alternating regions have exactly the two local sides
of the corresponding corner. -/
theorem LocallyShortestAxis.local_corner_of_geometric_alternation {g : G} (i : Bool)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (last : ∀ y : Cover, ∃ e o : ℤ,
      (∀ n, y ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, y ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    {x : Cover} (hit : x ∈ A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace) :
    let S := A.geometricSideOrbit g i
    x ∈ clippedShoreBoundary S 0 ∩ clippedShoreBoundary S 1 ∧
      ∃ N : Set Cover, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N,
        (y ∈ alternatingOpenRegion S 0 ↔ y ∈ S 0 \ closure (S 1)) ∧
        (y ∈ alternatingOpenRegion S 1 ↔ y ∈ S 1 ∪ (closure (S 0))ᶜ) := by
  let S := A.geometricSideOrbit g i
  have nested := A.closure_geometricSideOrbit_nested_of_disjoint_square i dim square last
  have first : x ∈ closure (S 0) \ S 0 := by
    change x ∈ closure (A.geometricSideOrbit g i 0) \ A.geometricSideOrbit g i 0
    rw [A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim]
    exact hit.1
  have second : x ∈ closure (S 1) \ S 1 := by
    change x ∈ closure (A.geometricSideOrbit g i 1) \ A.geometricSideOrbit g i 1
    rw [A.closure_geometricSideOrbit_sdiff_eq_image_trace g i dim, zpow_one]
    exact ⟨(regularDeckHomeomorph v g).symm x, hit.2, (regularDeckHomeomorph v g).apply_symm_apply x⟩
  exact ⟨mem_consecutive_clipped_boundaries S nested 0 first second,
    exists_local_corner_of_alternatingOpenRegions S (A.isOpen_geometricSideOrbit g i dim)
      nested last first second⟩

set_option maxHeartbeats 1000000 in
/-- The part of a middle trace between two other shores is compact
when the two neighbours agree on the side of each pole of the middle
trace, with opposite signs at its two poles. -/
theorem LocallyShortestAxis.isCompact_clipped_trace
    (B : LocallyShortestAxis v b) (C : LocallyShortestAxis v c)
    (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apartB : Disjoint P.points Q.points) (apartC : Disjoint P.points R.points) (i t : Bool)
    (posB : P.positive ∈ B.idealSide m t) (posC : P.positive ∈ C.idealSide m t)
    (negB : P.negative ∈ B.idealSide m (!t)) (negC : P.negative ∈ C.idealSide m (!t)) :
    IsCompact (A.trace ∩ (closure (B.side i) \ C.side i)) := by
  obtain ⟨QB, convexB⟩ := Q.exists_quasiconvex δ hyp
  obtain ⟨QC, convexC⟩ := R.exists_quasiconvex δ hyp
  have independentB := P.trivial_common_period_of_disjoint Q δ hyp apartB
  have independentC := P.trivial_common_period_of_disjoint R δ hyp apartC
  obtain ⟨L, compact, outside, _⟩ := exists_compact_of_regular_trace_in_ideal_corners
    v m a A.positions b c B.positions C.positions ambient dim δ QB QC hyp P.live convexB convexC
    independentB independentC A.finiteCut B.finiteCut C.finiteCut A.edge B.edge C.edge A.connected
    t t (!t) (!t) P.along P.against ⟨posB, posC⟩ ⟨negB, negC⟩
  apply compact.of_isClosed_subset
    ((isClosed_cutGeodesicTrace v 1 A.positions).inter
      (isClosed_closure.sdiff (isOpen_cutGeodesicSide v 1 C.positions dim i)))
  intro x hx
  have excludes (r : Bool) (both : x ∈ B.side r ∩ C.side r) : False := by
    by_cases same : r = i
    · exact hx.2.2 (same ▸ both.2)
    · have other := Bool.eq_not_of_ne same
      have inClosure := hx.2.1
      rw [closure_cutGeodesicSide_eq_compl_opposite B.positions dim] at inClosure
      exact inClosure (other ▸ both.1)
  by_contra miss
  exact (outside ⟨hx.1, miss⟩).elim (excludes t) (excludes (!t))

end Axis

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.geometricSideOrbit_thresholds_of_disjoint_square
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.isCompact_clipped_trace
