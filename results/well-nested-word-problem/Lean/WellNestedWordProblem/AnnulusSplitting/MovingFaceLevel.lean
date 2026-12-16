import WellNestedWordProblem.AnnulusSplitting.PerturbedAlternatingOrbit
import WellNestedWordProblem.AnnulusSplitting.CutJointStationarity

/-! The signed affine level of a face varies continuously with the
marks. This keeps the constraints imposed by the other two boundary
curves strict near the original contact. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusMovingFaceLevel {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

private theorem continuous_projective_parameter : Continuous sideParameter := by
  unfold sideParameter
  have squared : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  have rest : Continuous (fun r : ℝ => (1 - r) ^ 2) :=
    (continuous_const.sub continuous_id).pow 2
  exact squared.div (squared.add rest) (fun r => ne_of_gt (by
    change 0 < r ^ 2 + (1 - r) ^ 2
    nlinarith [sq_nonneg (r - 1 / 2)]))

private theorem continuous_realizeVertex_coord_of_positions
    {P : ℝ → CutEdge v a S → EdgePosition}
    (moving : ∀ e, Continuous (fun t => (P t e).val)) (e : CutEdge v a S) (i : V) :
    Continuous (fun t => ((cutNormalType v a S).realizeVertex (P t) e).1.val i) := by
  let edge := (cutNormalType v a S).edge e
  let param (t : ℝ) : unitInterval := ⟨(P t e).val, (P t e).property.1.le, (P t e).property.2.le⟩
  have cp : Continuous param := (moving e).subtype_mk _
  have pos : Continuous (fun t => (edge.realization (by decide) (edgeParameter edge.base (param t)))) :=
    (edge.realization (by decide)).continuous.comp ((edgeParameter edge.base).continuous.comp cp)
  have coordinate : Continuous (fun x : CosetCover v a => x.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (v.core (A := Geometry.Schreier.Vertex a)).continuous_proj)
  exact coordinate.comp pos

set_option maxHeartbeats 1800000 in
/-- Joint continuity of the face level in the time parameter and
the point of the face, for any continuous canonical cut coordinates. -/
theorem continuous_cutFaceLevel_of_continuous_positions
    {p : ℝ → CutEdge v a S → EdgePosition}
    (moving : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val))
    (f : CoverCell v a 3) :
    Continuous (fun z : ℝ × simplex f.base.val => cutFaceLevel v a (p z.1) f z.2) := by
  classical
  let T := cutNormalType v a S
  let P (t : ℝ) := projectivePositions (fun e => cutCoordinate v a e (p t e))
  have parameter (e : CutEdge v a S) : Continuous (fun t => (P t e).val) :=
    continuous_projective_parameter.comp (moving e)
  by_cases present : Nonempty (T.faceGerms f)
  · let g := Classical.choice present
    let c := NormalType.arcCorners g.val
    let q (z : ℝ × simplex f.base.val) := f.realization (by decide) z.2
    have faceLevel (z : ℝ × simplex f.base.val) :
        cutFaceLevel v a (p z.1) f z.2 = cutGermLevel v a (p z.1) g.val (q z) :=
      cutFaceLevel_of_germ v a (p z.1) z.2 g
    simp only [faceLevel]
    have pointCoord (i : V) : Continuous (fun z : ℝ × simplex f.base.val => (q z).1.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        ((v.core (A := Geometry.Schreier.Vertex a)).continuous_proj.comp ((f.realization (by decide)).continuous.comp continuous_snd)))
    have weight (e : CutEdge v a S) (i : V) :
        Continuous (fun z : ℝ × simplex f.base.val => (T.realizeVertex (P z.1) e).1.val i) :=
      (continuous_realizeVertex_coord_of_positions parameter e i).comp continuous_fst
    have leftWeight (t : ℝ) : 0 < (T.realizeVertex (P t) g.val.vertex).1.val c.first :=
      (T.realizeVertex_support (P t) g.val.vertex c.first).mpr (by rw [c.firstEdge]; simp)
    have rightWeight (t : ℝ) : 0 < (T.realizeVertex (P t) (T.other g.val).vertex).1.val c.last :=
      (T.realizeVertex_support (P t) (T.other g.val).vertex c.last).mpr (by rw [c.lastEdge]; simp)
    change Continuous (fun z : ℝ × simplex f.base.val =>
      (cutEndpointSign v a S g.val.vertex c.corner : ℝ) *
        ((q z).1.val c.first / (T.realizeVertex (P z.1) g.val.vertex).1.val c.first +
          (q z).1.val c.last / (T.realizeVertex (P z.1) (T.other g.val).vertex).1.val c.last - 1))
    exact continuous_const.mul ((((pointCoord c.first).div (weight g.val.vertex c.first)
      (fun z => (leftWeight z.1).ne')).add ((pointCoord c.last).div (weight (T.other g.val).vertex c.last)
        (fun z => (rightWeight z.1).ne'))).sub continuous_const)
  · have noGerm (z : ℝ × simplex f.base.val) :
        cutFaceLevel v a (p z.1) f z.2 = if ∀ i : f.base.val, liftedCellVertex v a f i ∈ S then 1 else -1 := by
      rw [cutFaceLevel, dite_eq_right present]
    simp only [noGerm]
    exact continuous_const


/-- The position of a cut germ in a specified chart of its face. -/
def cutGermFacePoint {f : CoverCell v a 3} (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) (face : g.face = f) (u : unitInterval) : simplex f.base.val :=
  ⟨(cutGermArc p g u).1.val, by
    obtain ⟨y, atY⟩ := (cutNormalType v a S).realizeArc_mem_realization
      (projectivePositions (fun e => cutCoordinate v a e (p e))) g face u
    have coords := congrArg (fun z : CosetCover v a => z.1.val) atY
    change y.val = (cutGermArc p g u).1.val at coords
    exact coords ▸ y.property⟩

@[simp] theorem realize_cutGermFacePoint {f : CoverCell v a 3} (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) (face : g.face = f) (u : unitInterval) :
    f.realization (by decide) (cutGermFacePoint p g face u) = cutGermArc p g u := by
  obtain ⟨y, atY⟩ := (cutNormalType v a S).realizeArc_mem_realization
    (projectivePositions (fun e => cutCoordinate v a e (p e))) g face u
  have coords : y.val = (cutGermFacePoint p g face u).val :=
    congrArg (fun z : CosetCover v a => z.1.val) atY
  rw [← Subtype.ext coords, atY]

set_option maxHeartbeats 1600000 in
/-- Varying the two marks and the germ parameter gives a continuous
path in the common face chart. -/
theorem continuousAt_cutGermFacePoint {p : ℝ → CutEdge v a S → EdgePosition}
    (moving : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val))
    {f : CoverCell v a 3} (g : CutGerm v a S) (face : g.face = f)
    {u : ℝ → unitInterval} {t₀ : ℝ} (hu : ContinuousAt u t₀) :
    ContinuousAt (fun t => cutGermFacePoint (p t) g face (u t)) t₀ := by
  have raw : ContinuousAt (fun t => (cutGermArc (p t) g (u t)).1.val) t₀ := by
    apply continuousAt_pi.mpr
    intro i
    let T := cutNormalType v a S
    let P (t : ℝ) := projectivePositions (fun e => cutCoordinate v a e (p t e))
    have parameter (e : CutEdge v a S) : Continuous (fun t => (P t e).val) :=
      continuous_projective_parameter.comp (moving e)
    have uCont : ContinuousAt (fun t => (u t : ℝ)) t₀ := continuous_subtype_val.continuousAt.comp (f := u) hu
    have vertex (e : CutEdge v a S) : ContinuousAt (fun t => (T.realizeVertex (P t) e).1.val i) t₀ :=
      (continuous_realizeVertex_coord_of_positions parameter e i).continuousAt
    change ContinuousAt (fun t => (T.realizeArc (P t) g (u t)).1.val i) t₀
    simp only [T.realizeArc_coord]
    have one : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t₀ := continuousAt_const
    exact ((one.sub uCont).mul (vertex g.vertex)).add
      (uCont.mul (vertex (T.other g).vertex))
  exact raw.codRestrict (fun t => (cutGermFacePoint (p t) g face (u t)).property)

omit [Fintype V] in
theorem continuous_deck_affine_coordinates (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (g : G) :
    let U := regularCutSide v a S
    let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    ∀ e,
      Continuous (fun t => (cutCoordinate v 1 e
        (((affineCutPositions p velocity t ∘ projectRegularCutEdge v a) ∘ E) e)).val) := by
  let U := regularCutSide v a S
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  dsimp only
  intro e
  let j : CutEdge v a S := projectRegularCutEdge v a (E e)
  have formula (t : ℝ) : cutCoordinate v 1 e
      (((affineCutPositions p velocity t ∘ projectRegularCutEdge v a) ∘ E) e) =
      positionAtArclength (cutArclength p j + t * velocity j) := by
    let q := affineCutPositions p velocity t j
    change cutCoordinate v 1 e q = _
    calc
      cutCoordinate v 1 e q = cutCoordinate v 1 (E e) q :=
        cutCoordinate_sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) e q
      _ = cutCoordinate v a j q :=
        cutCoordinate_mapSheet v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) (E e) q
      _ = _ := cutCoordinate_affineCutPositions p velocity t j
  change Continuous (fun t => (cutCoordinate v 1 e
    (((affineCutPositions p velocity t ∘ projectRegularCutEdge v a) ∘ E) e)).val)
  simp only [formula]
  let line (t : ℝ) := cutArclength p j + t * velocity j
  have exponential : Continuous (fun t => Real.exp (line t)) :=
    Real.continuous_exp.comp (continuous_const.add (continuous_id.mul continuous_const))
  exact exponential.div (continuous_const.add exponential) (fun t => by positivity)

set_option maxHeartbeats 3000000 in
/-- A continuous path in a fixed face stays on a prescribed strict
side near its starting position, even when the cut markers move. -/
theorem eventually_periodicCutSide_of_continuousAt_face
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (g : G) (i : Bool)
    (f : CoverCell v 1 3) {x : ℝ → simplex f.base.val} (hx : ContinuousAt x 0)
    (start : f.realization (by decide) (x 0) ∈ periodicCutSide p g i) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      f.realization (by decide) (x t) ∈ periodicCutSide (affineCutPositions p velocity t) g i := by
  let U := regularCutSide v a S
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  let q (t : ℝ) := affineCutPositions p velocity t
  let r (t : ℝ) := (q t ∘ projectRegularCutEdge v a) ∘ E
  let level (t : ℝ) := cutFaceLevel v 1 (r t) f (x t)
  have side (t : ℝ) : f.realization (by decide) (x t) ∈ periodicCutSide (q t) g i ↔
      onCutSide i (level t) := by
    change f.realization (by decide) (x t) ∈
      v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicSide v 1 (q t ∘ projectRegularCutEdge v a) i ↔ _
    rw [cutGeodesicSide_deckPullback (q t ∘ projectRegularCutEdge v a) g dim i]
    exact realize_mem_cutGeodesicSide_iff v 1 (r t) i (.face f) (x t)
  have positions : ∀ e : CutEdge v 1 (translateVertex g ⁻¹' U),
      Continuous (fun t => (cutCoordinate v 1 e (r t e)).val) :=
    continuous_deck_affine_coordinates p velocity g
  have continuousAtFace : ContinuousAt (fun z : ℝ × simplex f.base.val =>
      cutFaceLevel v 1 (r z.1) f z.2) (0, x 0) :=
    (continuous_cutFaceLevel_of_continuous_positions (p := r) positions f).continuousAt
  have trajectory : ContinuousAt (fun t : ℝ => (t, x t)) 0 := continuousAt_id.prodMk hx
  have continuousLevel : ContinuousAt level 0 :=
    continuousAtFace.comp (f := fun t : ℝ => (t, x t)) trajectory
  have sign : onCutSide i (level 0) :=
    (side 0).mp (by simpa only [q, affineCutPositions_zero] using start)
  have stable : ∀ᶠ t in 𝓝 (0 : ℝ), onCutSide i (level t) := by
    cases i
    · exact continuousLevel.tendsto.eventually (eventually_lt_nhds sign)
    · exact continuousLevel.tendsto.eventually (eventually_gt_nhds sign)
  exact stable.mono (fun t ht => (side t).mpr ht)

/-- The two outer bounds of the neighboring clips stay strict near a
point on both original boundaries. This leaves only the two incident
chords to decide which side of the new joint is retained. -/
theorem eventually_between_outer_periodic_sides_at_contact
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (g : G) (i : Bool)
    (nested : ∀ n : ℤ, closure (periodicCutSide p (g ^ (n + 2))⁻¹ i) ⊆ periodicCutSide p (g ^ n)⁻¹ i)
    (f : CoverCell v 1 3) {x : ℝ → simplex f.base.val} (hx : ContinuousAt x 0)
    (onZero : f.realization (by decide) (x 0) ∈
      closure (periodicCutSide p (g ^ (0 : ℤ))⁻¹ i) \ periodicCutSide p (g ^ (0 : ℤ))⁻¹ i)
    (onPrevious : f.realization (by decide) (x 0) ∈
      closure (periodicCutSide p (g ^ (-1 : ℤ))⁻¹ i) \ periodicCutSide p (g ^ (-1 : ℤ))⁻¹ i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), let q := affineCutPositions p velocity t
      f.realization (by decide) (x t) ∈
        periodicCutSide q (g ^ (-2 : ℤ))⁻¹ i \ closure (periodicCutSide q (g ^ (1 : ℤ))⁻¹ i) := by
  let D (n : ℤ) := periodicCutSide p (g ^ n)⁻¹ i
  have outward : closure (D 0) ⊆ D (-2) := by
    simpa only [show (-2 : ℤ) + 2 = 0 by norm_num] using nested (-2)
  have inward : closure (D 1) ⊆ D (-1) := by
    simpa only [show (-1 : ℤ) + 2 = 1 by norm_num] using nested (-1)
  have inOuter : f.realization (by decide) (x 0) ∈ D (-2) := outward onZero.1
  have offInner : f.realization (by decide) (x 0) ∉ closure (D 1) :=
    fun hz => onPrevious.2 (inward hz)
  have opposite : f.realization (by decide) (x 0) ∈ periodicCutSide p (g ^ (1 : ℤ))⁻¹ (!i) := by
    change f.realization (by decide) (x 0) ∉ closure (periodicCutSide p (g ^ (1 : ℤ))⁻¹ i) at offInner
    rwa [closure_periodicCutSide_eq_compl_opposite dim, mem_compl_iff, not_not] at offInner
  filter_upwards [eventually_periodicCutSide_of_continuousAt_face dim p velocity (g ^ (-2 : ℤ))⁻¹ i f hx inOuter,
    eventually_periodicCutSide_of_continuousAt_face dim p velocity (g ^ (1 : ℤ))⁻¹ (!i) f hx opposite]
    with t outer inner
  refine ⟨outer, ?_⟩
  rw [closure_periodicCutSide_eq_compl_opposite dim (affineCutPositions p velocity t) (g ^ (1 : ℤ))⁻¹ i]
  exact not_not.mpr inner


end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.continuous_cutFaceLevel_of_continuous_positions
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_periodicCutSide_of_continuousAt_face


#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_between_outer_periodic_sides_at_contact

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.continuousAt_cutGermFacePoint
