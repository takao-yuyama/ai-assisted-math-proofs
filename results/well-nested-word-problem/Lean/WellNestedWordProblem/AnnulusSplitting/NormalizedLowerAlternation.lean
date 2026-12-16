import WellNestedWordProblem.AnnulusSplitting.NormalizedPerturbedCorners

/-! On pulling the middle trace back to the reference axis, the
other reversing direction is obtained by multiplying the original
deck transformation by the inverse period on the left. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedLowerAlternation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

set_option maxHeartbeats 1200000 in
/-- Multiplying the pullback element on the left by a power of the
period does not change the side of a positioned periodic cut. -/
theorem periodicCutSide_zpow_mul
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (n : ℤ) (g : G) (i : Bool) :
    periodicCutSide p (a ^ n * g) i = periodicCutSide p g i := by
  let U := regularCutSide v a S
  let r := p ∘ projectRegularCutEdge v a
  let E : CutEdge v 1 (translateVertex (a ^ n) ⁻¹' U) ≃ CutEdge v 1 U :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet (a ^ n)) (identityDeckSheet_action (a ^ n))
  have shore : translateVertex (a ^ n) ⁻¹' U = U := by
    ext z
    change identityGraphToCoset v a (translateVertex (a ^ n) z) ∈ S ↔ identityGraphToCoset v a z ∈ S
    rw [project_translate]
  have sameSide {B : Set (V × Geometry.Schreier.Vertex (1 : G))} (same : B = U)
      (q : CutEdge v 1 B → EdgePosition)
      (agree : ∀ e : CutEdge v 1 U, q ⟨e.val, same.symm ▸ e.property⟩ = r e) :
      cutGeodesicSide v 1 q i = cutGeodesicSide v 1 r i := by
    subst B
    rw [show q = r from funext agree]
  have pulled : periodicCutSide p (a ^ n) i = cutGeodesicSide v 1 r i := by
    refine (cutGeodesicSide_deckPullback r (a ^ n) dim i).trans (sameSide shore (r ∘ E) fun e => ?_)
    apply congrArg p
    apply Subtype.ext
    change (identityGraphToCoset v a (translateVertex (a ^ n) e.val.1),
      identityGraphToCoset v a (translateVertex (a ^ n) e.val.2)) =
        (identityGraphToCoset v a e.val.1, identityGraphToCoset v a e.val.2)
    simp only [project_translate]
  change v.mapTotalSheet (translateIdentity (a ^ n * g)) ⁻¹' cutGeodesicSide v 1 r i =
    v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicSide v 1 r i
  rw [mapTotalSheet_deck_mul, ← preimage_preimage]
  exact congrArg (fun W => v.mapTotalSheet (translateIdentity g) ⁻¹' W) pulled

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedLowerAlternation {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

set_option maxHeartbeats 2600000 in
/-- After pulling the middle trace to the reference axis, the lower
fragment uses the alternating direction with generator a⁻¹ * N.deck
and the opposite sign to the upper fragment. -/
theorem normalized_reversing_lower_periodicCutSide_data
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (reverse : P.positive ∈ N.middle.idealSide m s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let h := a⁻¹ * N.deck
    let orbit := fun n : ℤ => periodicCutSide p (h ^ n)⁻¹ (!s)
    (∀ n : ℤ, closure (orbit (n + 2)) ⊆ orbit n) ∧
      (∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ orbit (2 * n) ↔ n ≤ e) ∧
        (∀ n, x ∈ orbit (2 * n + 1) ↔ n ≤ o)) ∧
      IsCompact (clippedShoreBoundary orbit 0) ∧
      Infinite (V × Schreier.Vertex (h ^ 2)) ∧ Nonempty (AxisPoles m h) ∧
      (∀ l n : ℤ, a ^ l = (MulAut.conj h a) ^ n → a ^ l = 1) := by
  let g := N.deck
  let h := a⁻¹ * g
  let f := regularDeckHomeomorph v a⁻¹
  let α := boundaryAction m δ hyp
  have periodTrace : f ⁻¹' A.trace = A.trace := by
    change v.mapTotalSheet (translateIdentity a⁻¹) ⁻¹' cutGeodesicTrace v 1 A.positions =
      cutGeodesicTrace v 1 A.positions
    rw [positions]
    simpa only [zpow_neg_one] using cutGeodesicTrace_lift_period_preimage v p (-1)
  have periodSide (j : Bool) : f ⁻¹' A.side j = A.side j := by
    change v.mapTotalSheet (translateIdentity a⁻¹) ⁻¹' cutGeodesicSide v 1 A.positions j =
      cutGeodesicSide v 1 A.positions j
    rw [positions]
    have ha := periodicCutSide_zpow_mul dim p (-1) 1 j
    rw [zpow_neg_one, mul_one] at ha
    exact ha.trans (periodicCutSide_one p j)
  have hits : (A.trace ∩ v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace).Nonempty := by
    obtain ⟨x, onA, onB⟩ := N.meets
    refine ⟨f x, ?_, ?_⟩
    · change x ∈ f ⁻¹' A.trace
      rwa [periodTrace]
    · rw [N.trace_eq] at onB
      change (v.mapTotalSheet (translateIdentity h⁻¹) ∘ v.mapTotalSheet (translateIdentity a⁻¹)) x ∈ A.trace
      rw [← mapTotalSheet_deck_mul, show h⁻¹ * a⁻¹ = g⁻¹ from by dsimp [h]; group]
      exact onB
  let W := v.mapTotalSheet (translateIdentity (h ^ (2 : ℤ))⁻¹) ⁻¹' A.trace
  have previous : f ⁻¹' W = N.previousTrace := by
    have factors : (h ^ (2 : ℤ))⁻¹ * a⁻¹ = ((MulAut.conj g a)⁻¹ * g ^ 2)⁻¹ := by
      have squarePower : h ^ (2 : ℤ) = h ^ (2 : ℕ) := zpow_natCast h 2
      rw [squarePower]
      simp only [h, pow_two, MulAut.conj_apply]
      group
    change v.mapTotalSheet (translateIdentity a⁻¹) ⁻¹'
      (v.mapTotalSheet (translateIdentity (h ^ (2 : ℤ))⁻¹) ⁻¹' A.trace) = _
    rw [preimage_preimage]
    change (v.mapTotalSheet (translateIdentity (h ^ (2 : ℤ))⁻¹) ∘
      v.mapTotalSheet (translateIdentity a⁻¹)) ⁻¹' A.trace = _
    rw [← mapTotalSheet_deck_mul, factors]
  have toPrevious (z : Cover) (hz : z ∈ W) : f.symm z ∈ N.previousTrace := by
    rw [← previous]
    change f (f.symm z) ∈ W
    rwa [f.apply_symm_apply]
  have square : Disjoint A.trace W := by
    apply Set.disjoint_left.mpr
    intro z onA onW
    have before : f.symm z ∈ A.trace := by
      rw [← periodTrace]
      change f (f.symm z) ∈ A.trace
      rwa [f.apply_symm_apply]
    exact Set.disjoint_left.mp previousDisjoint before (toPrevious z onW)
  have squareInside : W ⊆ A.side (!s) := by
    intro z hz
    have onSide := (good_crossing_squares_in_opposite_geodesic_sides tf ambient dim δ hyp positions N
      squareDisjoint previousDisjoint).2.1 (toPrevious z hz)
    rw [← periodSide] at onSide
    change f (f.symm z) ∈ A.side (!s) at onSide
    rwa [f.apply_symm_apply] at onSide
  have fixed (x : Boundary (wordDistance m) (1 : G)) (hx : x ∈ P.points) : α a⁻¹ x = x := by
    simpa only [zpow_neg_one] using P.period_zpow_fixes δ hyp (-1) hx
  have forwardStep (x : Boundary (wordDistance m) (1 : G)) : α h x = α a⁻¹ (α g x) := by
    change α (a⁻¹ * g) x = _
    rw [map_mul, Homeomorph.mul_apply]
  have apartG : Disjoint P.points (α g '' P.points) := (P.translatedBy_points δ hyp g) ▸ N.apart
  have apart : Disjoint P.points (α h '' P.points) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y, hy, rfl⟩
    have same : α g y = α h y :=
      (α a⁻¹).injective ((forwardStep y).symm.trans (fixed (α h y) hx).symm)
    exact Set.disjoint_left.mp apartG hx ⟨y, hy, same⟩
  have forward : α h P.positive ∈ A.idealSide m s := by
    have invariant := regular_period_preserves_ideal_side v m δ hyp dim a A.positions (-1) s
    rw [zpow_neg_one] at invariant
    rw [forwardStep]
    have moved : α a⁻¹ (α g P.positive) ∈ α a⁻¹ '' A.idealSide m s :=
      mem_image_of_mem (α a⁻¹) N.forward
    change α a⁻¹ '' A.idealSide m s = A.idealSide m s at invariant
    rwa [invariant] at moved
  have backward : α h⁻¹ P.positive ∈ A.idealSide m s := by
    have inv : h⁻¹ = g⁻¹ * a := by dsimp [h]; group
    have positive_fixed : α a P.positive = P.positive := by
      simpa only [zpow_one] using P.period_zpow_fixes δ hyp 1 (mem_insert _ _ : P.positive ∈ P.points)
    rw [inv, map_mul, Homeomorph.mul_apply, positive_fixed]
    exact N.backward_of_middle_side reverse
  obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf apart
  have common := P.trivial_common_period_of_disjoint (P.translatedBy δ hyp h) δ hyp
    ((P.translatedBy_points δ hyp h).symm ▸ apart)
  obtain ⟨nested, last, compact, infinite⟩ := reversing_geometricOrbit_data_of_square_side ambient oneEnd dim δ hyp
    A P H apart hits square forward backward squareInside
  have aligned : A.geometricSideOrbit h (!s) = fun n : ℤ => periodicCutSide p (h ^ n)⁻¹ (!s) := by
    funext n
    change v.mapTotalSheet (translateIdentity (h ^ n)⁻¹) ⁻¹' cutGeodesicSide v 1 A.positions (!s) = _
    rw [positions]
  rw [aligned] at nested last compact
  exact ⟨nested, last, compact, infinite, ⟨H⟩, common⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.periodicCutSide_zpow_mul
#print axioms WellNestedWordProblem.Classification.normalized_reversing_lower_periodicCutSide_data
