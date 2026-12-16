import WellNestedWordProblem.AnnulusSplitting.TransverseCornerSaving
import WellNestedWordProblem.AnnulusSplitting.PeriodicClippedSaving

/-! At an existing transverse crossing, points chosen in the open sides
of the two incident chords remain on the retained boundary pieces. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped UpperHalfPlane Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTransverseClippedSaving {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S T : Set (V × Geometry.Schreier.Vertex a)}

set_option maxHeartbeats 2100000 in
/-- A transverse intersection in an open set gives a point of the first
chord in that open set, on either prescribed strict side of the second. -/
theorem exists_cutGerm_point_in_open_on_side {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (h : CutGerm v a S) (j : CutGerm v a T) (hf : h.face = f) (jf : j.face = f)
    (cross : ChordsCross (cutGermPoint v a p h) (cutGermPoint v a p ((cutNormalType v a S).other h))
      (cutGermPoint v a q j) (cutGermPoint v a q ((cutNormalType v a T).other j)))
    {r s : unitInterval} (inside : (r : ℝ) ∈ Ioo 0 1)
    (meets : cutGermFacePoint p h hf r = cutGermFacePoint q j jf s) (i : Bool)
    {O : Set (CosetCover v a)} (openO : IsOpen O)
    (initial : f.realization (by decide) (cutGermFacePoint p h hf r) ∈ O) :
    ∃ u : unitInterval, u ≠ r ∧ f.realization (by decide) (cutGermFacePoint p h hf u) ∈ O ∧
      f.realization (by decide) (cutGermFacePoint p h hf u) ∈ cutGeodesicSide v a q i := by
  let U := (cutGermArc p h ∘ chordParameter) ⁻¹' O ∩ Ioo (0 : ℝ) 1
  have clamp : Continuous chordParameter := continuous_projIcc
  have openU : IsOpen U := (openO.preimage ((continuous_cutGermArc p h).comp clamp)).inter isOpen_Ioo
  have onR : chordParameter (r : ℝ) = r := Subtype.ext (chordParameter_value r.property)
  have atR : (r : ℝ) ∈ U := ⟨by
    change cutGermArc p h (chordParameter r) ∈ O
    rw [onR, ← realize_cutGermFacePoint p h hf]
    exact initial, inside⟩
  obtain ⟨l, u, around, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openU.mem_nhds atR)
  obtain ⟨x, lx, xr⟩ := exists_between around.1
  obtain ⟨y, ry, yu⟩ := exists_between around.2
  have inX : x ∈ U := sub ⟨lx, xr.trans around.2⟩
  have inY : y ∈ U := sub ⟨around.1.trans ry, yu⟩
  have before : chordParameter x < r := by
    change (chordParameter x : ℝ) < (r : ℝ)
    simpa only [chordParameter_value (Ioo_subset_Icc_self inX.2)] using xr
  have after : r < chordParameter y := by
    change (r : ℝ) < (chordParameter y : ℝ)
    simpa only [chordParameter_value (Ioo_subset_Icc_self inY.2)] using ry
  have inOpen {t : ℝ} (ht : t ∈ U) :
      f.realization (by decide) (cutGermFacePoint p h hf (chordParameter t)) ∈ O := by
    rw [realize_cutGermFacePoint]
    exact ht.1
  rcases cutGeodesicSide_of_bracketing_transverse_meeting p q h j hf jf cross before after meets i with hx | hy
  · exact ⟨chordParameter x, before.ne, inOpen inX, hx⟩
  · exact ⟨chordParameter y, after.ne.symm, inOpen inY, hy⟩

local notation "U" => regularCutSide v a S
local notation "π" => projectRegularCutEdge v a

variable (g : G)
local notation "W" => translateVertex g ⁻¹' U
local notation "E" => sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) (S := U)

set_option maxHeartbeats 8200000 in
/-- An original transverse corner saves a fixed positive amount after
the increase in period length, in the actual clipped pieces of a
sufficiently small affine perturbation with injective velocity. -/
theorem ShortestCut.eventually_affine_previous_clipped_saving_of_transverse
    (m : ShortestCut v a S) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool)
    (nested : ∀ n : ℤ, closure (periodicCutSide m.positions (g ^ (n + 2))⁻¹ i) ⊆
      periodicCutSide m.positions (g ^ n)⁻¹ i)
    (velocity : CutEdge v a S → ℝ) (injective : Function.Injective velocity)
    (h : CutGerm v 1 U) (j : CutGerm v 1 W) (commonFace : h.face = j.face)
    (cross : ChordsCross (cutGermPoint v 1 (m.positions ∘ π) h)
      (cutGermPoint v 1 (m.positions ∘ π) ((cutNormalType v 1 U).other h))
      (cutGermPoint v 1 ((m.positions ∘ π) ∘ E) j)
      (cutGermPoint v 1 ((m.positions ∘ π) ∘ E) ((cutNormalType v 1 W).other j))) :
    ∃ margin > 0, ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      let placed := affineCutPositions m.positions velocity t
      let B : PositionedRegularCut v a := ⟨S, m.cut, placed ∘ π⟩
      ∃ z : CosetCover v 1,
        cutFaceChordsCross v 1 (B.orbitCutPositions g 0) (B.orbitCutPositions g (-1)) h.face ∧
        z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) 0 ∧
        z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) (-1) ∧
        z ∈ range (h.face.realization (by decide)) ∧
        PreviousClippedSaving B g i h.face z
          (cutTotalLength v a m.cut placed - cutTotalLength v a m.cut m.positions + margin) := by
  let deckEdges : CutEdge v 1 W ≃ RegularCutEdge v a S := E
  let placed (t : ℝ) := affineCutPositions m.positions velocity t
  let p (t : ℝ) := placed t ∘ π
  let q (t : ℝ) := p t ∘ deckEdges
  let f := h.face
  have hf : h.face = f := rfl
  have jf : j.face = f := commonFace.symm
  let F := f.realization (by decide)
  let D (r : CutEdge v a S → EdgePosition) (n : ℤ) := periodicCutSide r (g ^ n)⁻¹ i
  have zeroSide (r : CutEdge v a S → EdgePosition) (side : Bool) :
      periodicCutSide r (g ^ (0 : ℤ))⁻¹ side = cutGeodesicSide v 1 (r ∘ π) side := by
    simp only [zpow_zero, inv_one, periodicCutSide_one]
  have previousSide (r : CutEdge v a S → EdgePosition) :
      D r (-1) = cutGeodesicSide v 1 ((r ∘ π) ∘ deckEdges) i := by
    dsimp only [D]
    rw [zpow_neg_one, inv_inv]
    exact cutGeodesicSide_deckPullback (r ∘ π) g dim i
  have leftBoundary (r : CutEdge v a S → EdgePosition) (u : unitInterval) :
      F (cutGermFacePoint (r ∘ π) h hf u) ∈ closure (D r 0) \ D r 0 := by
    rw [show D r 0 = _ from zeroSide r i, closure_cutGeodesicSide_sdiff_eq_trace _ dim]
    change f.realization (by decide) (cutGermFacePoint (r ∘ π) h hf u) ∈ _
    rw [realize_cutGermFacePoint]
    exact cutGermArc_mem_cutGeodesicTrace (r ∘ π) h u
  have rightBoundary (r : CutEdge v a S → EdgePosition) (u : unitInterval) :
      F (cutGermFacePoint ((r ∘ π) ∘ deckEdges) j jf u) ∈ closure (D r (-1)) \ D r (-1) := by
    rw [previousSide, closure_cutGeodesicSide_sdiff_eq_trace _ dim]
    change f.realization (by decide) (cutGermFacePoint ((r ∘ π) ∘ deckEdges) j jf u) ∈ _
    exact (realize_cutGermFacePoint ((r ∘ π) ∘ deckEdges) j jf u).symm ▸
      cutGermArc_mem_cutGeodesicTrace ((r ∘ π) ∘ deckEdges) j u
  let r (t : ℝ) := chordParameter (cutGermIntersectionParameter (p t) (q t) h j)
  let s (t : ℝ) := chordParameter (cutGermIntersectionParameter (q t) (p t) j h)
  have placedZero : placed 0 = m.positions := affineCutPositions_zero m.positions velocity
  have cross0 : ChordsCross (cutGermPoint v 1 (p 0) h)
      (cutGermPoint v 1 (p 0) ((cutNormalType v 1 U).other h)) (cutGermPoint v 1 (q 0) j)
      (cutGermPoint v 1 (q 0) ((cutNormalType v 1 W).other j)) := by
    have atP : p 0 = m.positions ∘ π := congrArg (fun r => r ∘ π) placedZero
    have atQ : q 0 = (m.positions ∘ π) ∘ deckEdges := congrArg
      (fun r : RegularCutEdge v a S → EdgePosition => r ∘ deckEdges) atP
    rw [atP, atQ]
    exact cross
  obtain ⟨rInside, sInside, meet⟩ := cutGermFacePoints_eq_at_transverse_intersection h j hf jf cross0
  have interiorR : (r 0 : ℝ) ∈ Ioo 0 1 := by
    dsimp only [r]
    exact (chordParameter_value (Ioo_subset_Icc_self rInside)).symm ▸ rInside
  have interiorS : (s 0 : ℝ) ∈ Ioo 0 1 := by
    dsimp only [s]
    exact (chordParameter_value (Ioo_subset_Icc_self sInside)).symm ▸ sInside
  let start := F (cutGermFacePoint (p 0) h hf (r 0))
  have atStartRight : start = F (cutGermFacePoint (q 0) j jf (s 0)) := congrArg F meet
  have startZero : start ∈ closure (D m.positions 0) \ D m.positions 0 := by
    rw [← placedZero]
    exact leftBoundary (placed 0) (r 0)
  have startPrevious : start ∈ closure (D m.positions (-1)) \ D m.positions (-1) := by
    rw [atStartRight, ← placedZero]
    exact rightBoundary (placed 0) (s 0)
  let O := D m.positions (-2) \ closure (D m.positions 1)
  let B₀ : PositionedRegularCut v a := ⟨S, m.cut, m.positions ∘ π⟩
  have openO : IsOpen O := (B₀.isOpen_geometricSideOrbit g i dim (-2)).sdiff isClosed_closure
  have outsideBounds : closure (D m.positions 0) ⊆ D m.positions (-2) := by
    simpa only [show (-2 : ℤ) + 2 = 0 by norm_num] using nested (-2)
  have insideBounds : closure (D m.positions 1) ⊆ D m.positions (-1) := by
    simpa only [show (-1 : ℤ) + 2 = 1 by norm_num] using nested (-1)
  have startIn : start ∈ O := ⟨outsideBounds startZero.1, fun hz => startPrevious.2 (insideBounds hz)⟩
  obtain ⟨u, apartU, uOuter, uSign⟩ :=
    exists_cutGerm_point_in_open_on_side (p 0) (q 0) h j hf jf cross0 interiorR meet i openO startIn
  obtain ⟨w, apartW, wOuter, wSign⟩ :=
    exists_cutGerm_point_in_open_on_side (q 0) (p 0) j h jf hf cross0.symm interiorS meet.symm (!i)
      openO (atStartRight ▸ startIn)
  let x (t : ℝ) := cutGermFacePoint (p t) h hf u
  let y (t : ℝ) := cutGermFacePoint (q t) j jf w
  have movingP := continuous_projected_affine_coordinates m.positions velocity
  have movingQ := continuous_deck_affine_coordinates m.positions velocity g
  have hx : ContinuousAt x 0 := continuousAt_cutGermFacePoint movingP h hf continuousAt_const
  have hy : ContinuousAt y 0 := continuousAt_cutGermFacePoint movingQ j jf continuousAt_const
  have leftPrevious : F (x 0) ∈ D m.positions (-1) := by
    rw [← placedZero, previousSide]
    exact uSign
  have leftOpposite : F (x 0) ∈ periodicCutSide m.positions (g ^ (1 : ℤ))⁻¹ (!i) := by
    have off := uOuter.2
    change F (x 0) ∉ closure (periodicCutSide m.positions (g ^ (1 : ℤ))⁻¹ i) at off
    rwa [closure_periodicCutSide_eq_compl_opposite dim, mem_compl_iff, not_not] at off
  have rightOuter : F (y 0) ∈ D m.positions (-2) := wOuter.1
  have rightOpposite : F (y 0) ∈ periodicCutSide m.positions (g ^ (0 : ℤ))⁻¹ (!i) := by
    rw [← placedZero, zeroSide]
    exact wSign
  have keepLeftPrevious := eventually_periodicCutSide_of_continuousAt_face
    dim m.positions velocity (g ^ (-1 : ℤ))⁻¹ i f hx leftPrevious
  have keepLeftOpposite := eventually_periodicCutSide_of_continuousAt_face
    dim m.positions velocity (g ^ (1 : ℤ))⁻¹ (!i) f hx leftOpposite
  have keepRightOuter := eventually_periodicCutSide_of_continuousAt_face
    dim m.positions velocity (g ^ (-2 : ℤ))⁻¹ i f hy rightOuter
  have keepRightOpposite := eventually_periodicCutSide_of_continuousAt_face
    dim m.positions velocity (g ^ (0 : ℤ))⁻¹ (!i) f hy rightOpposite
  let length (t : ℝ) := cutTotalLength v a m.cut (placed t)
  have hl : ContinuousAt length 0 :=
    (differentiableAt_cutTotalLength_affine m.cut m.positions velocity 0).continuousAt
  obtain ⟨margin, marginPos, lengthSaved⟩ :=
    eventually_transverse_cutGerm_corner_saving_gt movingP movingQ h j hf jf cross0 u w apartU.symm apartW hl
  obtain ⟨_, _, keepsCross⟩ := moving_cutGerm_transverse_meeting movingP movingQ h j cross0
  have retains := (keepLeftPrevious.and (keepLeftOpposite.and (keepRightOuter.and keepRightOpposite))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨margin, marginPos, ?_⟩
  filter_upwards [retains, keepsCross.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
    lengthSaved.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
    eventually_affineCutPositions_preserve_deck_nesting dim m.cut m.positions velocity injective]
    with t held crossNow saving orders
  dsimp only
  let B : PositionedRegularCut v a := ⟨S, m.cut, p t⟩
  have nestedNow (n : ℤ) : closure (B.geometricSideOrbit g i (n + 2)) ⊆ B.geometricSideOrbit g i n :=
    orders.2 _ _ _ _ (nested n)
  have excludes (z : CosetCover v 1) (n : ℤ)
      (onOpposite : z ∈ periodicCutSide (placed t) (g ^ n)⁻¹ (!i)) :
      z ∉ closure (D (placed t) n) := by
    change z ∉ closure (periodicCutSide (placed t) (g ^ n)⁻¹ i)
    rw [closure_periodicCutSide_eq_compl_opposite dim]
    exact not_not.mpr onOpposite
  have zeroNext : (-1 : ℤ) + 1 = 0 := by norm_num
  have leftClip : F (x t) ∈ clippedShoreBoundary (B.geometricSideOrbit g i) 0 := by
    change F (x t) ∈ clippedShoreBoundary (D (placed t)) 0
    rw [clippedShoreBoundary, zero_sub, zero_add]
    exact ⟨leftBoundary (placed t) u, subset_closure held.1,
      fun hz => excludes _ 1 held.2.1 (subset_closure hz)⟩
  have rightClip : F (y t) ∈ clippedShoreBoundary (B.geometricSideOrbit g i) (-1) := by
    change F (y t) ∈ clippedShoreBoundary (D (placed t)) (-1)
    rw [clippedShoreBoundary, zeroNext, show (-1 : ℤ) - 1 = -2 by norm_num]
    exact ⟨rightBoundary (placed t) w, subset_closure held.2.2.1,
      fun hz => excludes _ 0 held.2.2.2 (subset_closure hz)⟩
  obtain ⟨_, _, joint⟩ := cutGermFacePoints_eq_at_transverse_intersection h j hf jf crossNow
  let z := F (cutGermFacePoint (p t) h hf (r t))
  have onZero : z ∈ closure (D (placed t) 0) \ D (placed t) 0 := leftBoundary (placed t) (r t)
  have onPrevious : z ∈ closure (D (placed t) (-1)) \ D (placed t) (-1) := by
    change F (cutGermFacePoint (p t) h hf (r t)) ∈ _
    rw [show cutGermFacePoint (p t) h hf (r t) = cutGermFacePoint (q t) j jf (s t) from joint]
    exact rightBoundary (placed t) (s t)
  have both : z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) (-1) ∩
      clippedShoreBoundary (B.geometricSideOrbit g i) 0 := by
    simpa only [zeroNext] using mem_consecutive_clipped_boundaries (B.geometricSideOrbit g i)
      nestedNow (-1) onPrevious (zeroNext.symm ▸ onZero)
  have faceCross : cutFaceChordsCross v 1 (p t) (q t) f := ⟨h, j, hf, jf, crossNow⟩
  have positionsB : B.positions = placed t ∘ π := rfl
  have orbitCross := (B.previous_cross_gives_face_joint dim positionsB g i nestedNow f faceCross).1
  let X := cutGermIdealArc (p t) h u
  let J := cutGermIdealArc (p t) h (r t)
  let Y := cutGermIdealArc (q t) j w
  have strict : cutTotalLength v a m.cut (placed t) - cutTotalLength v a m.cut m.positions + margin <
      min (dist X J) (min (dist J Y) (dist X J + dist J Y - dist X Y)) := by
    change cutTotalLength v a m.cut (placed t) - cutTotalLength v a m.cut (placed 0) + margin <
      min (dist X J) (min (dist J Y) (dist X J + dist J Y - dist X Y)) at saving
    rwa [placedZero] at saving
  exact ⟨z, orbitCross, both.2, both.1, ⟨_, rfl⟩,
    B.previous_clipped_saving_of_located_points g i f z (F (x t)) (F (y t))
      ⟨leftClip, ⟨x t, rfl⟩⟩ ⟨rightClip, ⟨y t, rfl⟩⟩ X J Y
      (coordinates_cutGermIdealArc_eq_facePoint (p t) h hf (r t))
      (coordinates_cutGermIdealArc_eq_facePoint (p t) h hf u)
      (coordinates_cutGermIdealArc_eq_facePoint (q t) j jf w) strict⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.eventually_affine_previous_clipped_saving_of_transverse
