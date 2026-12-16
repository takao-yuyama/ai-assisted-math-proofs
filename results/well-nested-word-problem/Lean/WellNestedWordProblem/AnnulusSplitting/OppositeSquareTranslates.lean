import WellNestedWordProblem.AnnulusSplitting.GoodCrossingTriple

/-! The predecessor of the normalized square is disjoint from the
original axis. In the preserving case a crossing predecessor would
put its fixed points in incompatible ideal corners. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusOppositeSquareTranslates {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "X" => Boundary (wordDistance m) (1 : G)

/-- Replacing the translating element by its preceding period step
keeps the middle trace, its signed ideal sides, and the images of
the reference poles. The predecessor is the square for that step. -/
theorem normalized_crossing_previous_transport
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s) :
    let b := MulAut.conj N.deck a
    let h := N.deck * a⁻¹
    h * N.deck = b⁻¹ * N.deck ^ 2 ∧
      v.mapTotalSheet (translateIdentity (h ^ 2)⁻¹) ⁻¹' A.trace = N.previousTrace ∧
      N.middle.trace = v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace ∧
      (∀ j, boundaryAction m δ hyp h '' A.idealSide m j = N.middle.idealSide m j) ∧
      (∀ x ∈ P.points, boundaryAction m δ hyp h x = boundaryAction m δ hyp N.deck x) := by
  let α := boundaryAction m δ hyp
  let b := MulAut.conj N.deck a
  let h := N.deck * a⁻¹
  have reparametrized : h = b⁻¹ * N.deck := by
    change N.deck * a⁻¹ = (N.deck * a * N.deck⁻¹)⁻¹ * N.deck
    group
  have product : h * N.deck = b⁻¹ * N.deck ^ 2 := by rw [reparametrized, pow_two, mul_assoc]
  have shiftedSquare : h ^ 2 = (b⁻¹ * N.deck ^ 2) * a⁻¹ := by
    calc h ^ 2 = h * h := pow_two h
      _ = h * (N.deck * a⁻¹) := rfl
      _ = (h * N.deck) * a⁻¹ := (mul_assoc _ _ _).symm
      _ = (b⁻¹ * N.deck ^ 2) * a⁻¹ := by rw [product]
  have squareTrace : v.mapTotalSheet (translateIdentity (h ^ 2)⁻¹) ⁻¹' A.trace = N.previousTrace := by
    rw [shiftedSquare]
    simpa only [zpow_neg_one] using A.trace_translate_right_period positions (b⁻¹ * N.deck ^ 2) (-1)
  have hTrace : N.middle.trace = v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace :=
    N.trace_eq.trans (by simpa only [zpow_neg_one] using
      (A.trace_translate_right_period positions N.deck (-1)).symm)
  have hSides (j : Bool) : α h '' A.idealSide m j = N.middle.idealSide m j := by
    have stable : α a⁻¹ '' A.idealSide m j = A.idealSide m j := by
      simpa only [zpow_neg_one] using regular_period_preserves_ideal_side v m δ hyp dim a A.positions (-1) j
    calc α h '' A.idealSide m j = α N.deck '' (α a⁻¹ '' A.idealSide m j) := by
          rw [show h = N.deck * a⁻¹ from rfl, map_mul, Set.image_image]
          rfl
      _ = N.middle.idealSide m j := by rw [stable, N.sides_eq]
  have hOnPoles (x : X) (hx : x ∈ P.points) : α h x = α N.deck x := by
    have fixed := P.period_zpow_fixes δ hyp (-1) hx
    rw [zpow_neg_one] at fixed
    rw [show h = N.deck * a⁻¹ from rfl, map_mul, Homeomorph.mul_apply, fixed]
  exact ⟨product, squareTrace, hTrace, hSides, hOnPoles⟩

set_option maxHeartbeats 2500000 in
/-- The preceding translate in the normalized crossing is disjoint
from the original axis. -/
theorem normalized_crossing_previous_disjoint [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s) :
    Disjoint A.trace N.previousTrace := by
  let α := boundaryAction m δ hyp
  let b := MulAut.conj N.deck a
  let h := N.deck * a⁻¹
  obtain ⟨product, squareTrace, hTrace, hSides, hOnPoles⟩ :=
    normalized_crossing_previous_transport dim δ hyp positions N
  have hPoles : α h '' P.points = N.poles.points :=
    (Set.image_congr hOnPoles).trans (P.translatedBy_points δ hyp N.deck).symm
  have apartH : Disjoint P.points (α h '' P.points) := hPoles.symm ▸ N.apart
  obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf apartH
  have forward : α h P.positive ∈ A.idealSide m s :=
    (hOnPoles _ (mem_insert _ _)).symm ▸ N.forward
  by_cases reverse : P.positive ∈ N.middle.idealSide m s
  · have backward : α h⁻¹ P.positive ∈ A.idealSide m s := by
      obtain ⟨x, hx, eq⟩ := (hSides s).symm ▸ reverse
      have inverse : α h⁻¹ P.positive = x := by
        rw [← eq, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      exact inverse.symm ▸ hx
    have disjoint := (square_disjoint_and_relative_ends_of_reversing_crossing one base loops noThree dim δ hyp
      A P H apartH (hTrace ▸ N.meets) s forward backward).1
    exact squareTrace ▸ disjoint
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  have cover : P.positive ∈ N.middle.idealSide m s ∪ N.middle.idealSide m (!s) :=
    (N.middle.idealSide_properties N.poles ambient dim δ hyp s).2.1.symm ▸ mem_univ _
  have back := cover.resolve_left reverse
  obtain ⟨C, traceC, sidesC⟩ := N.middle.exists_deck_translate δ hyp dim h
  have onPrevious : C.trace = N.previousTrace := by
    change C.trace = v.mapTotalSheet (translateIdentity (b⁻¹ * N.deck ^ 2)⁻¹) ⁻¹' A.trace
    rw [traceC, N.trace_eq, ← product, mul_inv_rev h N.deck, mapTotalSheet_deck_mul v N.deck⁻¹ h⁻¹]
    rfl
  let R := N.poles.translatedBy δ hyp h
  have movesQR : α h '' N.poles.points = R.points := (N.poles.translatedBy_points δ hyp h).symm
  have apartQR := disjoint_image_of_injective (α h).injective N.apart
  rw [hPoles, movesQR] at apartQR
  have squarePoles : R.points = α (h ^ 2) '' P.points := by
    rw [← movesQR, ← hPoles, Set.image_image, pow_two, map_mul α h h]
    rfl
  have apartPR : Disjoint P.points R.points := by
    rw [squarePoles]
    exact P.disjoint_positivePower_translate H δ hyp
      (P.disjoint_of_disjoint_translate H δ hyp apartH) (by decide : (2 : ℕ) ≠ 0)
  have posA : R.positive ∈ A.idealSide m (!s) := by
    change α h (α N.deck P.positive) ∈ _
    rw [← Homeomorph.mul_apply, ← map_mul, product]
    exact N.previous_positive
  by_contra gone
  have hit : (A.trace ∩ C.trace).Nonempty := onPrevious.symm ▸ Set.not_disjoint_iff.mp gone
  obtain ⟨j, pos, neg⟩ := C.poles_on_opposite_idealSides R A P ambient oneEnd dim δ hyp
    (R.trivial_common_period_of_disjoint P δ hyp apartPR.symm) (inter_comm A.trace C.trace ▸ hit)
  have matchSign := A.sign_unique_off_poles P ambient dim δ hyp
    (Set.disjoint_left.mp apartPR.symm (mem_insert _ _)) pos posA
  have negA : R.negative ∈ A.idealSide m s := by simpa only [matchSign, Bool.not_not] using neg
  have posB : R.positive ∈ N.middle.idealSide m s := hSides s ▸ ⟨N.poles.positive, N.forward, rfl⟩
  have negB : R.negative ∈ N.middle.idealSide m (!s) :=
    hSides (!s) ▸ ⟨N.poles.negative, N.negative ambient oneEnd dim, rfl⟩
  obtain ⟨t, negCorner, posCorner⟩ := A.opposite_idealCorners_third_sides P N.middle C N.poles R
    ambient oneEnd dim δ hyp N.trivial_common_period
    (P.trivial_common_period_of_disjoint R δ hyp apartPR)
    (N.poles.trivial_common_period_of_disjoint R δ hyp apartQR) N.meets (!s) (!s)
    ⟨posA, by simpa only [Bool.not_not] using posB⟩
    ⟨by simpa only [Bool.not_not] using negA, negB⟩
  have qNeg : N.poles.negative ∈ C.idealSide m s := by
    rw [← sidesC s]
    refine ⟨P.negative, ?_, hOnPoles _ (mem_insert_of_mem _ (mem_singleton _))⟩
    simpa only [Bool.not_not] using N.reference_negative ambient oneEnd dim back
  have qInNeg : N.poles.negative ∈ A.idealSide m (!s) ∩ N.middle.idealSide m (!s) :=
    ⟨N.negative ambient oneEnd dim, N.middle.poles_subset_idealSide N.poles ambient dim δ hyp (!s)
      (mem_insert_of_mem _ (mem_singleton _))⟩
  have cornerSign := C.sign_unique_off_poles R ambient dim δ hyp
    (Set.disjoint_left.mp apartQR (mem_insert_of_mem _ (mem_singleton _))) (negCorner qInNeg) qNeg
  have fixed : α h H.positive = H.positive := H.period_fixes δ hyp (mem_insert _ _)
  obtain ⟨⟨i, inAB⟩, _, offQ⟩ := fixed_point_mem_equal_sign_ideal_corner A N.middle P N.poles
    ambient dim δ hyp h hSides hPoles N.apart fixed
  obtain ⟨⟨l, inBC⟩, _, offR⟩ := fixed_point_mem_equal_sign_ideal_corner N.middle C N.poles R
    ambient dim δ hyp h sidesC movesQR apartQR fixed
  have same := N.middle.sign_unique_off_poles N.poles ambient dim δ hyp offQ inAB.2 inBC.1
  have inC : H.positive ∈ C.idealSide m i := same.symm ▸ inBC.2
  by_cases isPos : i = s
  · have onPos : H.positive ∈ A.idealSide m (!(!s)) ∩ N.middle.idealSide m (!(!s)) := by
      simpa only [Bool.not_not, isPos] using inAB
    have other : H.positive ∈ C.idealSide m (!s) := cornerSign ▸ posCorner onPos
    exact (Bool.eq_not_self s).mp
      (C.sign_unique_off_poles R ambient dim δ hyp offR (isPos ▸ inC) other)
  · have isNeg : i = !s := Bool.eq_not_of_ne isPos
    have other : H.positive ∈ C.idealSide m s := cornerSign ▸ negCorner (isNeg ▸ inAB)
    exact (Bool.eq_not_self s).mp
      (C.sign_unique_off_poles R ambient dim δ hyp offR other (isNeg ▸ inC))

/-- The two disjoint translates used to delimit the complementary
portions of the middle axis in §10. -/
theorem exists_good_crossing_with_disjoint_previous [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {g : G} (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ (s : Bool) (N : NormalizedAxisCrossing A P δ hyp s),
      Disjoint A.trace N.squareTrace ∧ Disjoint A.trace N.previousTrace := by
  obtain ⟨s, N, good⟩ := exists_good_normalized_crossing_square tf one base loops noThree dim δ hyp
    A P positions apart first
  exact ⟨s, N, good, normalized_crossing_previous_disjoint tf one base loops noThree dim δ hyp positions N⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.normalized_crossing_previous_transport
#print axioms WellNestedWordProblem.Classification.normalized_crossing_previous_disjoint
#print axioms WellNestedWordProblem.Classification.exists_good_crossing_with_disjoint_previous
