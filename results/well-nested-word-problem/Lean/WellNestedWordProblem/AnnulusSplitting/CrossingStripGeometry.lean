import WellNestedWordProblem.AnnulusSplitting.OppositeSquareTranslates
import WellNestedWordProblem.AnnulusSplitting.DisjointIdealSides

/-! The two translates of the original axis delimit portions of the
middle axis on opposite geometric sides of the original. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingStripGeometry {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (wordDistance m) (1 : G)
local notation "Cover" => CosetCover v (1 : G)

private theorem deck_total_surjective (g : G) :
    Function.Surjective (v.mapTotalSheet (translateIdentity g)) := by
  rintro ⟨q, sheet⟩
  obtain ⟨other, rfl⟩ := (identityDeckSheet g).surjective sheet
  exact ⟨⟨q, other⟩, rfl⟩

set_option maxHeartbeats 1800000 in
/-- The square and its predecessor lie in opposite geometric sides
of the first axis. Both of them meet the middle axis. -/
theorem good_crossing_squares_in_opposite_geodesic_sides
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    N.squareTrace ⊆ A.side s ∧ N.previousTrace ⊆ A.side (!s) ∧
      Disjoint N.squareTrace N.previousTrace ∧ (N.middle.trace ∩ N.squareTrace).Nonempty ∧
      (N.middle.trace ∩ N.previousTrace).Nonempty := by
  let α := boundaryAction m δ hyp
  let translated (g : G) (W : Set Cover) := v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' W
  let h := N.deck * a⁻¹
  obtain ⟨product, square, hTrace, _, hOnPoles⟩ := normalized_crossing_previous_transport dim δ hyp positions N
  have firstApart : Disjoint P.points (α N.deck '' P.points) := by
    rw [← P.translatedBy_points]
    exact N.apart
  have prevApart : Disjoint P.points (α h '' P.points) := by
    rw [Set.image_congr hOnPoles]
    exact firstApart
  have previousPole : α (h ^ 2) P.positive ∈ A.idealSide m (!s) := by
    rw [pow_two, map_mul α h h, Homeomorph.mul_apply, hOnPoles _ (mem_insert _ _),
      ← Homeomorph.mul_apply, ← map_mul, product]
    exact N.previous_positive
  have inSide (g : G) (apart : Disjoint P.points (α g '' P.points)) (j : Bool)
      (disjoint : Disjoint A.trace (translated (g ^ 2) A.trace))
      (pole : α (g ^ 2) P.positive ∈ A.idealSide m j) : translated (g ^ 2) A.trace ⊆ A.side j := by
    obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf apart
    have apartSquare := P.disjoint_positivePower_translate H δ hyp
      (P.disjoint_of_disjoint_translate H δ hyp apart) (by decide : (2 : ℕ) ≠ 0)
    obtain ⟨C, trace, _⟩ := A.exists_deck_translate δ hyp dim (g ^ 2)
    change C.trace = translated (g ^ 2) A.trace at trace
    let Q := P.translatedBy δ hyp (g ^ 2)
    have apartQ : Disjoint P.points Q.points := (P.translatedBy_points δ hyp (g ^ 2)).symm ▸ apartSquare
    have sub := A.trace_subset_side_of_disjoint_poles C P Q ambient dim δ hyp
      apartQ (trace.symm ▸ disjoint) j pole
    exact trace ▸ sub
  have upper : N.squareTrace ⊆ A.side s := inSide N.deck firstApart s squareDisjoint N.square_positive
  change translated (h ^ 2) A.trace = N.previousTrace at square
  have lower : N.previousTrace ⊆ A.side (!s) := square ▸
    inSide h prevApart (!s) (square.symm ▸ previousDisjoint) previousPole
  have sides : Disjoint (A.side s) (A.side (!s)) := by
    cases s
    · exact (disjoint_cutGeodesicSides v 1 A.positions).symm
    · exact disjoint_cutGeodesicSides v 1 A.positions
  have composition (g k : G) (W : Set Cover) : translated (g * k) W = translated g (translated k W) := by
    change v.mapTotalSheet (translateIdentity (g * k)⁻¹) ⁻¹' W =
      v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' (v.mapTotalSheet (translateIdentity k⁻¹) ⁻¹' W)
    rw [mul_inv_rev, mapTotalSheet_deck_mul]
    rfl
  have crosses (g : G) (toMiddle : translated g A.trace = N.middle.trace) :
      (N.middle.trace ∩ translated (g * N.deck) A.trace).Nonempty := by
    have middleTrace : N.middle.trace = translated N.deck A.trace := N.trace_eq
    obtain ⟨x, onA, onB⟩ := N.meets
    obtain ⟨y, hy⟩ := deck_total_surjective (v := v) g⁻¹ x
    refine ⟨y, ?_, ?_⟩
    · rw [← toMiddle]
      change v.mapTotalSheet (translateIdentity g⁻¹) y ∈ A.trace
      exact hy.symm ▸ onA
    · rw [composition, ← middleTrace]
      change v.mapTotalSheet (translateIdentity g⁻¹) y ∈ N.middle.trace
      exact hy.symm ▸ onB
  have crossesSquare : (N.middle.trace ∩ N.squareTrace).Nonempty := by
    change (N.middle.trace ∩ translated (N.deck ^ 2) A.trace).Nonempty
    rw [pow_two]
    exact crosses N.deck N.trace_eq.symm
  have crossesPrevious := crosses h hTrace.symm
  rw [product] at crossesPrevious
  exact ⟨upper, lower, sides.mono upper lower, crossesSquare, crossesPrevious⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.good_crossing_squares_in_opposite_geodesic_sides
