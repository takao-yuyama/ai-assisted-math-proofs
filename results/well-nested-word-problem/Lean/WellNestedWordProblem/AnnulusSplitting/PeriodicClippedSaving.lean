import WellNestedWordProblem.AnnulusSplitting.ContactProbeLocation
import WellNestedWordProblem.AnnulusSplitting.PeriodicContactSaving

/-! Near a departing contact the actual periodic probes remain in the
two retained arcs, with the same first-order margin as in the face. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped UpperHalfPlane Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicClippedSaving {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "U" => regularCutSide v a S
local notation "π" => projectRegularCutEdge v a

omit [Fintype V] in
theorem continuous_projected_affine_coordinates (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (e : RegularCutEdge v a S) :
    Continuous (fun t => (cutCoordinate v 1 e ((affineCutPositions p velocity t ∘ π) e)).val) := by
  let j : CutEdge v a S := π e
  have formula (t : ℝ) : cutCoordinate v 1 e ((affineCutPositions p velocity t ∘ π) e) =
      positionAtArclength (cutArclength p j + t * velocity j) := by
    let q := affineCutPositions p velocity t j
    change cutCoordinate v 1 e q = _
    calc
      cutCoordinate v 1 e q = cutCoordinate v a j q :=
        cutCoordinate_mapSheet v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) e q
      _ = _ := cutCoordinate_affineCutPositions p velocity t j
  simp only [formula]
  let line (t : ℝ) := cutArclength p j + t * velocity j
  have exponential : Continuous (fun t => Real.exp (line t)) :=
    Real.continuous_exp.comp (continuous_const.add (continuous_id.mul continuous_const))
  exact exponential.div (continuous_const.add exponential) (fun t => by positivity)

variable (g : G)
local notation "W" => translateVertex g ⁻¹' U
local notation "E" => sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) (S := U)

set_option maxHeartbeats 5900000 in
/-- The local saving at a departing contact of a shortest periodic cut
is attained in the actual alternating clipped pieces. -/
theorem ShortestCut.exists_affine_previous_clipped_saving
    (m : ShortestCut v a S) (outside : ∀ k : ℤ, a ^ k ≠ g)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool)
    (nested : ∀ n : ℤ, closure (periodicCutSide m.positions (g ^ (n + 2))⁻¹ i) ⊆
      periodicCutSide m.positions (g ^ n)⁻¹ i)
    (h : CutGerm v 1 U) (j : CutGerm v 1 W)
    (commonFace : h.face = j.face)
    (commonEdge : cutEdgeCell v 1 U h.vertex = cutEdgeCell v 1 W j.vertex)
    (meeting : cutGermPoint v 1 (m.positions ∘ π) h = cutGermPoint v 1 ((m.positions ∘ π) ∘ E) j)
    (departing : cutGermPoint v 1 (m.positions ∘ π) ((cutNormalType v 1 U).other h) ≠
      cutGermPoint v 1 ((m.positions ∘ π) ∘ E) ((cutNormalType v 1 W).other j)) :
    ∃ (velocity : CutEdge v a S → ℝ) (σ : ℝ), Function.Injective velocity ∧ 0 < σ ∧
      ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
        let q := affineCutPositions m.positions velocity t
        let B : PositionedRegularCut v a := ⟨S, m.cut, q ∘ π⟩
        ∃ z : CosetCover v 1,
          cutFaceChordsCross v 1 (B.orbitCutPositions g 0) (B.orbitCutPositions g (-1)) h.face ∧
          z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) 0 ∧
          z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) (-1) ∧
          z ∈ range (h.face.realization (by decide)) ∧
          PreviousClippedSaving B g i h.face z
            (cutTotalLength v a m.cut q - cutTotalLength v a m.cut m.positions + σ * t) := by
  obtain ⟨velocity, σ, injective, σPos, witnesses⟩ :=
    m.exists_affine_deck_contact_corner_probes g outside h j commonFace commonEdge meeting departing
  let placed (t : ℝ) := affineCutPositions m.positions velocity t
  let p (t : ℝ) := placed t ∘ π
  let q (t : ℝ) := p t ∘ E
  let f := h.face
  have hf : h.face = f := rfl
  have jf : j.face = f := commonFace.symm
  let F := f.realization (by decide)
  let r (t : ℝ) := cutGermIntersectionParameter (p t) (q t) h j
  let s (t : ℝ) := cutGermIntersectionParameter (q t) (p t) j h
  have limits : ContinuousAt r 0 ∧ r 0 = 0 ∧ ContinuousAt s 0 ∧ s 0 = 0 :=
    m.deck_contact_parameters_at_zero g h j commonFace commonEdge meeting departing velocity
  obtain ⟨hr, r0, hs, s0⟩ := limits
  let oldLeft := m.positions ∘ π
  let oldRight := oldLeft ∘ E
  let start := cutGermFacePoint oldLeft h hf 0
  have same : start = cutGermFacePoint oldRight j jf 0 :=
    cutGermFacePoint_zero_eq_of_cutGermPoint_eq oldLeft oldRight h j hf jf meeting
  let D (q : CutEdge v a S → EdgePosition) (n : ℤ) := periodicCutSide q (g ^ n)⁻¹ i
  have zeroSide (q : CutEdge v a S → EdgePosition) : D q 0 = cutGeodesicSide v 1 (q ∘ π) i := by
    simp only [D, zpow_zero, inv_one, periodicCutSide_one]
  have previousSide (q : CutEdge v a S → EdgePosition) :
      D q (-1) = cutGeodesicSide v 1 ((q ∘ π) ∘ E) i := by
    dsimp only [D]
    rw [zpow_neg_one, inv_inv]
    exact cutGeodesicSide_deckPullback (q ∘ π) g dim i
  have startZero : F start ∈ closure (D m.positions 0) \ D m.positions 0 := by
    rw [zeroSide, closure_cutGeodesicSide_sdiff_eq_trace _ dim]
    change f.realization (by decide) (cutGermFacePoint oldLeft h hf 0) ∈ _
    rw [realize_cutGermFacePoint]
    exact cutGermArc_mem_cutGeodesicTrace oldLeft h 0
  have startPrevious : F start ∈ closure (D m.positions (-1)) \ D m.positions (-1) := by
    rw [previousSide, closure_cutGeodesicSide_sdiff_eq_trace _ dim, same]
    change f.realization (by decide) (cutGermFacePoint oldRight j jf 0) ∈ cutGeodesicTrace v 1 oldRight
    exact (realize_cutGermFacePoint oldRight j jf 0).symm ▸ cutGermArc_mem_cutGeodesicTrace oldRight j 0
  let leftPath (b : Bool) (t : ℝ) := cutGermContactProbe (p t) h hf (r t) b
  let rightPath (b : Bool) (t : ℝ) := cutGermContactProbe (q t) j jf (s t) b
  have leftStart (b : Bool) : leftPath b 0 = start := by
    simp only [leftPath, r0, cutGermContactProbe_zero, p, placed, affineCutPositions_zero, oldLeft, start]
  have rightStart (b : Bool) : rightPath b 0 = start := by
    have q0 : q 0 = oldRight := by
      simp only [q, p, placed, affineCutPositions_zero, oldRight, oldLeft]
    calc
      rightPath b 0 = cutGermContactProbe oldRight j jf 0 b := by
        dsimp only [rightPath]
        rw [q0, s0]
      _ = cutGermFacePoint oldRight j jf 0 := cutGermContactProbe_zero oldRight j jf b
      _ = start := same.symm
  have leftStable (b : Bool) : ∀ᶠ t in 𝓝 (0 : ℝ), F (leftPath b t) ∉ closure (D (placed t) 1) := by
    have continuousPath : ContinuousAt (leftPath b) 0 :=
      continuousAt_cutGermContactProbe (continuous_projected_affine_coordinates m.positions velocity) h hf hr b
    have hit := eventually_between_outer_periodic_sides_at_contact dim m.positions velocity g i nested f
      continuousPath (by rw [leftStart]; exact startZero) (by rw [leftStart]; exact startPrevious)
    exact hit.mono (fun t ht => ht.2)
  have rightStable (b : Bool) : ∀ᶠ t in 𝓝 (0 : ℝ), F (rightPath b t) ∈ D (placed t) (-2) := by
    have continuousPath : ContinuousAt (rightPath b) 0 :=
      continuousAt_cutGermContactProbe (continuous_deck_affine_coordinates m.positions velocity g) j jf hs b
    have hit := eventually_between_outer_periodic_sides_at_contact dim m.positions velocity g i nested f
      continuousPath (by rw [rightStart]; exact startZero) (by rw [rightStart]; exact startPrevious)
    exact hit.mono (fun t ht => ht.1)
  have outer : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, ∀ b,
      F (leftPath b t) ∉ closure (D (placed t) 1) ∧ F (rightPath b t) ∈ D (placed t) (-2) := by
    have allSides : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b,
        F (leftPath b t) ∉ closure (D (placed t) 1) ∧ F (rightPath b t) ∈ D (placed t) (-2) := by
      filter_upwards [leftStable false, leftStable true, rightStable false, rightStable true] with
        t first second third fourth
      intro b
      cases b
      · exact ⟨first, third⟩
      · exact ⟨second, fourth⟩
    exact allSides.filter_mono nhdsWithin_le_nhds
  refine ⟨velocity, σ, injective, σPos, ?_⟩
  filter_upwards [witnesses, outer, eventually_affineCutPositions_preserve_deck_nesting dim m.cut
    m.positions velocity injective] with t data stable moved
  dsimp only
  let B : PositionedRegularCut v a := ⟨S, m.cut, p t⟩
  have aligned (n : ℤ) : B.geometricSideOrbit g i n = D (placed t) n := rfl
  have nestedNow (n : ℤ) :
      closure (B.geometricSideOrbit g i (n + 2)) ⊆ B.geometricSideOrbit g i n := by
    rw [aligned, aligned]
    exact moved.2 _ _ _ _ (nested n)
  have cross : cutFaceChordsCross v 1 (p t) (q t) f := ⟨h, j, hf, jf, data.2.1⟩
  have atZero : B.geometricSideOrbit g i 0 = cutGeodesicSide v 1 (p t) i := zeroSide (placed t)
  have atPrevious : B.geometricSideOrbit g i (-1) = cutGeodesicSide v 1 (q t) i := previousSide (placed t)
  obtain ⟨z, onZero, onPrevious, onFace, saving⟩ :=
    B.previous_clipped_saving_of_contact_probes g i dim nestedNow h j hf jf atZero atPrevious
      data.2.1 data.2.2 stable
  have positionsB : B.positions = placed t ∘ π := rfl
  have orbitCross := (B.previous_cross_gives_face_joint dim positionsB g i nestedNow f cross).1
  exact ⟨z, orbitCross, onZero, onPrevious, onFace, saving⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.exists_affine_previous_clipped_saving

