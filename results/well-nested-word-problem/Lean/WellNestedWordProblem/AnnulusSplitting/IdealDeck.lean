import WellNestedWordProblem.AnnulusSplitting.IdealCorners
import WellNestedWordProblem.AnnulusSplitting.GeodesicDeck

/-! Deck translation of word-labelled regions induces the standard
boundary action on their ideal boundaries. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusIdealDeck {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

local notation "Cover" => CosetCover v (1 : G)
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "O" => Geometry.wordDistance m
local notation "BoundaryAtOne" => Geometry.RayBoundary.Boundary (Geometry.wordDistance m) (1 : G)

private theorem boundaryAccumulationOfLabels_move (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (g : G) {W : Set G} {x : BoundaryAtOne} (hx : x ∈ boundaryAccumulationOfLabels m W) :
    boundaryAction m δ hyp g x ∈ boundaryAccumulationOfLabels m ((g * ·) '' W) := by
  intro k
  let R := 3 * (O).d 1 g + 3 * δ
  let s := k + (O).d 1 g + R
  obtain ⟨n, hn, w, hw, deep⟩ := hx s
  let y := boundaryAction m δ hyp g x
  have gap : k ≤ s := by dsimp [s]; omega
  refine ⟨n, gap.trans hn, g * w, ⟨w, hw, rfl⟩, ?_⟩
  have near : (O).d ((repr y).pt n) (g * (repr x).pt n) ≤ R := moved_track m δ hyp g x n
  have bridge := (O).triangle ((repr y).pt n) (g * (repr x).pt n) (g * w)
  have dist : (O).d (g * (repr x).pt n) (g * w) = (O).d ((repr x).pt n) w :=
    MullerSchupp.CenterGeometry.dist_translate m.norm g ((repr x).pt n) w
  rw [dist] at bridge
  have norm := (O).triangle g 1 (g * w)
  have inv : (O).d g (g * w) = (O).d 1 w := by
    have shift : (O).d (g * 1) (g * w) = (O).d 1 w := MullerSchupp.CenterGeometry.dist_translate m.norm g 1 w
    rwa [mul_one] at shift
  rw [inv, (O).symm g 1] at norm
  change Deep (Geometry.wordDistance m) 1 k ((repr y).pt n) (g * w)
  unfold Deep at deep ⊢
  rw [(repr x).rad] at deep
  rw [(repr y).rad]
  dsimp only [s] at deep
  omega

/-- Left translation of a set of word labels translates its accumulation
set by the boundary action. -/
theorem boundaryAccumulationOfLabels_translate (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (g : G) (W : Set G) :
    boundaryAction m δ hyp g '' boundaryAccumulationOfLabels m W =
      boundaryAccumulationOfLabels m ((g * ·) '' W) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact boundaryAccumulationOfLabels_move m δ hyp g hx
  · intro y hy
    have back := boundaryAccumulationOfLabels_move m δ hyp g⁻¹ hy
    rw [image_image, show (fun z : G => g⁻¹ * (g * z)) = id from funext (fun z => inv_mul_cancel_left g z),
      image_id] at back
    refine ⟨boundaryAction m δ hyp g⁻¹ y, back, ?_⟩
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- The deck map sends active vertices to the corresponding active vertices. -/
theorem activeVertex_map_deck_iff (g : G) (z : Cover) (x : Vertex) :
    activeVertex v 1 (v.mapTotalSheet (translateIdentity g) z) (translateVertex g x) ↔ activeVertex v 1 z x := by
  change (z.1 ∈ openStar K x.1 ∧ v.sheetAt (v.mapTotalSheet (translateIdentity g) z) x.1 =
    translateIdentity g x.2) ↔ (z.1 ∈ openStar K x.1 ∧ v.sheetAt z x.1 = x.2)
  rw [v.sheetAt_mapTotalSheet (translateIdentity g) (translateIdentity_rightAct g)]
  exact and_congr_right (fun _ => (identityDeckSheet g).injective.eq_iff)

private theorem regionLabels_map_deck (g : G) (W : Set Cover) :
    regionLabels v (v.mapTotalSheet (translateIdentity g) '' W) = (g * ·) '' regionLabels v W := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, u, active, rfl⟩
    let y := translateVertex g⁻¹ u
    have back : translateVertex g y = u := by
      change translateVertex g (translateVertex g⁻¹ u) = u
      rw [← translateVertex_mul, mul_inv_cancel, translateVertex_one]
    exact ⟨y.2.out, ⟨z, hz, y, (activeVertex_map_deck_iff v g z y).mp (back ▸ active), rfl⟩,
      (translated_vertex_out g y).symm.trans (congrArg (fun w : Vertex => w.2.out) back)⟩
  · rintro ⟨_, ⟨z, hz, u, active, rfl⟩, rfl⟩
    exact ⟨v.mapTotalSheet (translateIdentity g) z, ⟨z, hz, rfl⟩, translateVertex g u,
      (activeVertex_map_deck_iff v g z u).mpr active, translated_vertex_out g u⟩

/-- A deck translate of any region has the translated ideal boundary. -/
theorem regionIdealBoundary_translate (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (g : G) (W : Set Cover) :
    regionIdealBoundary v m (v.mapTotalSheet (translateIdentity g) '' W) =
      boundaryAction m δ hyp g '' regionIdealBoundary v m W := by
  change boundaryAccumulationOfLabels m (regionLabels v _) = _
  rw [regionLabels_map_deck v g W, boundaryAccumulationOfLabels_translate m δ hyp g]

omit [Fintype V] [DecidableEq V] in
private theorem cutSideLabels_translate_preimage (g : G) (A : Set Vertex) (i : Bool) :
    (g * ·) '' cutSideLabels (translateVertex g ⁻¹' A) i = cutSideLabels A i := by
  have same (x : Vertex) : x ∈ cutVertexSide 1 (translateVertex g ⁻¹' A) i ↔
      translateVertex g x ∈ cutVertexSide 1 A i := by cases i <;> rfl
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨translateVertex g y, (same y).mp hy, translated_vertex_out g y⟩
  · rintro ⟨y, hy, rfl⟩
    let z := translateVertex g⁻¹ y
    have back : translateVertex g z = y := by
      change translateVertex g (translateVertex g⁻¹ y) = y
      rw [← translateVertex_mul, mul_inv_cancel, translateVertex_one]
    exact ⟨z.2.out, ⟨z, (same z).mpr (back ▸ hy), rfl⟩,
      (translated_vertex_out g z).symm.trans (congrArg (fun w : Vertex => w.2.out) back)⟩

/-- Pullback of a vertex cut by a deck transformation has the
corresponding pullback of its ideal sides, for any positions. -/
theorem regionIdealBoundary_cutGeodesicSide_translate (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (g : G) {A : Set Vertex} (p : CutEdge v 1 A → EdgePosition)
    (q : CutEdge v 1 (translateVertex g ⁻¹' A) → EdgePosition) (i : Bool) :
    boundaryAction m δ hyp g '' regionIdealBoundary v m (cutGeodesicSide v 1 q i) =
      regionIdealBoundary v m (cutGeodesicSide v 1 p i) := by
  rw [regionIdealBoundary_side_eq_labelBoundary v m q dim i, regionIdealBoundary_side_eq_labelBoundary v m p dim i,
    boundaryAccumulationOfLabels_translate m δ hyp g, cutSideLabels_translate_preimage g A i]

/-- Each integral power of the cyclic period preserves each ideal side. -/
theorem regular_period_preserves_ideal_side (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : RegularCutEdge v a S → EdgePosition) (k : ℤ) (i : Bool) :
    boundaryAction m δ hyp (a ^ k) '' regionIdealBoundary v m (cutGeodesicSide v 1 p i) =
      regionIdealBoundary v m (cutGeodesicSide v 1 p i) := by
  have invariant : translateVertex (a ^ k) ⁻¹' regularCutSide v a S = regularCutSide v a S := by
    ext z
    change identityGraphToCoset v a (translateVertex (a ^ k) z) ∈ S ↔ identityGraphToCoset v a z ∈ S
    rw [project_translate]
  have labels := cutSideLabels_translate_preimage (a ^ k) (regularCutSide v a S) i
  rw [invariant] at labels
  rw [regionIdealBoundary_side_eq_labelBoundary v m p dim i, boundaryAccumulationOfLabels_translate m δ hyp (a ^ k), labels]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regionIdealBoundary_translate
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regionIdealBoundary_cutGeodesicSide_translate
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regular_period_preserves_ideal_side
