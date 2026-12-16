import WellNestedWordProblem.AnnulusSplitting.ClippedContactProbes
import WellNestedWordProblem.AnnulusSplitting.MovingFaceLevel
import Mathlib.Topology.Order.ProjIcc

/-! A transverse crossing determines the parameters of both probes.
In a face the signs on either side of the joint select the probes
retained by the clipping. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open scoped UpperHalfPlane

/-- The same transverse chords determine the joint parameters for all
choices of the two probe directions. -/
theorem ChordCornerProbes.parameters_eq_of_cross {a b c d : ℍ}
    {first second : Bool} {bound : ℝ}
    (probe : ChordCornerProbes a b c d first second bound) (cross : ChordsCross a b c d) :
    probe.leftParam = lineIntersectionParameter (coordinates a) (coordinates b) (coordinates c) (coordinates d) ∧
    probe.rightParam = lineIntersectionParameter (coordinates c) (coordinates d) (coordinates a) (coordinates b) := by
  have different (u v : ℝ) (across : u * v < 0) : u - v ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at across
    exact across.not_ge (mul_self_nonneg v)
  have meet := probe.joint_left.symm.trans probe.joint_right
  exact ⟨(lineIntersectionParameter_eq_of_blend_eq meet (different _ _ cross.2)).symm,
    (lineIntersectionParameter_eq_of_blend_eq meet.symm (different _ _ cross.1)).symm⟩

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped UpperHalfPlane Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusContactProbeLocation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S T : Set (V × Geometry.Schreier.Vertex a)}

abbrev chordParameter (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one t

theorem chordParameter_value {t : ℝ} (inside : t ∈ Icc (0 : ℝ) 1) :
    (chordParameter t : ℝ) = t := by
  rw [chordParameter, projIcc_of_mem _ inside]

/-- The face chart of a point at the indicated fraction of the
intersection parameter. Projection to the interval gives a continuous
definition also at the limiting contact. -/
def cutGermContactProbe {f : CoverCell v a 3} (p : CutEdge v a S → EdgePosition)
    (h : CutGerm v a S) (face : h.face = f) (t : ℝ) (forward : Bool) : simplex f.base.val :=
  cutGermFacePoint p h face (chordParameter (contactProbeFactor forward * t))

theorem faceCoordinates_cutGermFacePoint {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S) (face : h.face = f) (t : unitInterval) :
    faceCoordinates f.base (cutGermFacePoint p h face t).val =
      blend (t : ℝ) (coordinates (cutGermPoint v a p h))
        (coordinates (cutGermPoint v a p ((cutNormalType v a S).other h))) := by
  subst f
  exact realizeArc_projective_coordinates (fun e => cutCoordinate v a e (p e)) h t

private theorem faceCoordinates_contactProbe {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S) (face : h.face = f)
    {t : ℝ} (small : t ∈ Ioo 0 (1 / 2)) (forward : Bool) :
    faceCoordinates f.base (cutGermContactProbe p h face t forward).val =
      blend (contactProbeFactor forward * t) (coordinates (cutGermPoint v a p h))
        (coordinates (cutGermPoint v a p ((cutNormalType v a S).other h))) := by
  rw [cutGermContactProbe, faceCoordinates_cutGermFacePoint,
    chordParameter_value (Ioo_subset_Icc_self (contactProbeParameter_mem small forward))]


/-- Equal initial ideal marks in a common face are the same simplex point. -/
theorem cutGermFacePoint_zero_eq_of_cutGermPoint_eq {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (h : CutGerm v a S) (j : CutGerm v a T) (hf : h.face = f) (jf : j.face = f)
    (meet : cutGermPoint v a p h = cutGermPoint v a q j) :
    cutGermFacePoint p h hf 0 = cutGermFacePoint q j jf 0 := by
  apply Subtype.ext
  apply faceCoordinates_injOn f.base (cutGermFacePoint p h hf 0).property (cutGermFacePoint q j jf 0).property
  rw [faceCoordinates_cutGermFacePoint, faceCoordinates_cutGermFacePoint]
  simp [blend, meet]

@[simp] theorem cutGermContactProbe_zero {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S) (hf : h.face = f) (side : Bool) :
    cutGermContactProbe p h hf 0 side = cutGermFacePoint p h hf 0 := by
  have zero : chordParameter 0 = 0 := by
    apply Subtype.ext
    exact chordParameter_value (by simp)
  simp only [cutGermContactProbe, mul_zero, zero]

theorem continuousAt_cutGermContactProbe {p : ℝ → CutEdge v a S → EdgePosition}
    (moving : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val))
    {f : CoverCell v a 3} (h : CutGerm v a S) (hf : h.face = f)
    {r : ℝ → ℝ} (hr : ContinuousAt r 0) (side : Bool) :
    ContinuousAt (fun t => cutGermContactProbe (p t) h hf (r t) side) 0 := by
  have c : Continuous chordParameter := continuous_projIcc
  have q : ContinuousAt (fun t => contactProbeFactor side * r t) 0 := continuousAt_const.mul hr
  exact continuousAt_cutGermFacePoint moving h hf (c.continuousAt.comp q)

private theorem cutGermFacePoint_eq_simplexPath {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S) (face : h.face = f) (t : unitInterval) :
    cutGermFacePoint p h face t =
      simplexPath (cutGermFacePoint p h face 0) (cutGermFacePoint p h face 1) t := by
  apply Subtype.ext
  funext i
  rw [simplexPath_val, AffineMap.lineMap_apply_module]
  let N := cutNormalType v a S
  let P := projectivePositions (fun e => cutCoordinate v a e (p e))
  change (N.realizeArc P h t).1.val i =
    (1 - (t : ℝ)) * (N.realizeArc P h 0).1.val i + (t : ℝ) * (N.realizeArc P h 1).1.val i
  rw [N.realizeArc_coord, Path.source, Path.target]

set_option maxHeartbeats 1800000 in
/-- Parameters on either side of a transverse intersection give
points on opposite open sides of the other trace. -/
theorem cutGeodesicSide_of_bracketing_transverse_meeting {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (h : CutGerm v a S) (j : CutGerm v a T) (hf : h.face = f) (jf : j.face = f)
    (cross : ChordsCross (cutGermPoint v a p h) (cutGermPoint v a p ((cutNormalType v a S).other h))
      (cutGermPoint v a q j) (cutGermPoint v a q ((cutNormalType v a T).other j)))
    {lo join hi s : unitInterval} (before : lo < join) (after : join < hi)
    (meets : cutGermFacePoint p h hf join = cutGermFacePoint q j jf s) (i : Bool) :
    f.realization (by decide) (cutGermFacePoint p h hf lo) ∈ cutGeodesicSide v a q i ∨
      f.realization (by decide) (cutGermFacePoint p h hf hi) ∈ cutGeodesicSide v a q i := by
  let x := cutGermFacePoint p h hf 0
  let y := cutGermFacePoint p h hf 1
  have zero : cutFaceLevel v a q f (simplexPath x y join) = 0 := by
    rw [← cutGermFacePoint_eq_simplexPath p h hf, meets]
    apply (cutFaceLevel_eq_zero_iff v a q f _).mpr
    rw [realize_cutGermFacePoint]
    exact cutGermArc_mem_cutGeodesicTrace q j s
  have endOff : cutFaceLevel v a q f y ≠ 0 := by
    intro hit
    obtain ⟨u, atEnd⟩ := (cutFaceLevel_eq_zero_iff_mem_germ v a q ⟨j, jf⟩ y).mp hit
    change cutGermArc q j u = f.realization (by decide) y at atEnd
    have chart := congrArg (fun z : CosetCover v a => faceCoordinates f.base z.1.val) atEnd
    change faceCoordinates f.base (cutGermFacePoint q j jf u).val = faceCoordinates f.base y.val at chart
    rw [faceCoordinates_cutGermFacePoint, show y = cutGermFacePoint p h hf 1 from rfl,
      faceCoordinates_cutGermFacePoint] at chart
    have atFar : coordinates (cutGermPoint v a p ((cutNormalType v a S).other h)) =
        blend (u : ℝ) (coordinates (cutGermPoint v a q j))
          (coordinates (cutGermPoint v a q ((cutNormalType v a T).other j))) := by
      simpa [blend] using chart.symm
    have test := cross.2
    unfold chordSideProduct at test
    rw [atFar] at test
    have zeroDet (c d : Coordinates) (t : ℝ) : determinant c d (blend t c d) = 0 := by
      simp [determinant, blend]
      ring
    rw [zeroDet, mul_zero] at test
    exact (lt_irrefl 0) test
  have different : cutFaceLevel v a q f y ≠ cutFaceLevel v a q f x := by
    intro same
    apply endOff
    rw [cutFaceLevel_simplexPath, ← same] at zero
    linarith only [zero]
  have signs := opposite_cutFaceLevel_at_parameters q f x y before after zero different
  have side (t : unitInterval)
      (sign : onCutSide i (cutFaceLevel v a q f (simplexPath x y t))) :
      f.realization (by decide) (cutGermFacePoint p h hf t) ∈ cutGeodesicSide v a q i := by
    rw [cutGermFacePoint_eq_simplexPath p h hf]
    exact (realize_mem_cutGeodesicSide_iff v a q i (.face f) _).mpr sign
  rcases signs with forwardPos | backwardPos <;> cases i
  · exact Or.inl (side lo forwardPos.1)
  · exact Or.inr (side hi forwardPos.2)
  · exact Or.inr (side hi backwardPos.2)
  · exact Or.inl (side lo backwardPos.1)

set_option maxHeartbeats 1800000 in
/-- The short points on a chord straddle the other cut at a transverse
meeting, so either strict side can be chosen. -/
theorem exists_contactProbe_mem_cutGeodesicSide {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (h : CutGerm v a S) (j : CutGerm v a T) (hf : h.face = f) (jf : j.face = f)
    (cross : ChordsCross (cutGermPoint v a p h) (cutGermPoint v a p ((cutNormalType v a S).other h))
      (cutGermPoint v a q j) (cutGermPoint v a q ((cutNormalType v a T).other j)))
    {r : ℝ} (small : r ∈ Ioo 0 (1 / 2)) {s : unitInterval}
    (meets : cutGermFacePoint p h hf (chordParameter r) = cutGermFacePoint q j jf s)
    (i : Bool) :
    ∃ forward : Bool, f.realization (by decide) (cutGermContactProbe p h hf r forward) ∈
      cutGeodesicSide v a q i := by
  let join := chordParameter r
  let probe (b : Bool) := chordParameter (contactProbeFactor b * r)
  have rMem : r ∈ Icc 0 1 := ⟨small.1.le, small.2.le.trans (by norm_num)⟩
  have phase (b : Bool) : (probe b : ℝ) = contactProbeFactor b * r :=
    chordParameter_value (Ioo_subset_Icc_self (contactProbeParameter_mem small b))
  have before : probe false < join := by
    change (probe false : ℝ) < (join : ℝ)
    rw [phase, chordParameter_value rMem]
    dsimp [contactProbeFactor]
    linarith only [small.1]
  have after : join < probe true := by
    change (join : ℝ) < (probe true : ℝ)
    rw [chordParameter_value rMem, phase]
    dsimp [contactProbeFactor]
    linarith only [small.1]
  rcases cutGeodesicSide_of_bracketing_transverse_meeting p q h j hf jf cross before after meets i with lo | hi
  · exact ⟨false, lo⟩
  · exact ⟨true, hi⟩

/-- The parameter on the first cut germ where it meets the second. -/
abbrev cutGermIntersectionParameter (p : CutEdge v a S → EdgePosition)
    (q : CutEdge v a T → EdgePosition) (h : CutGerm v a S) (j : CutGerm v a T) : ℝ :=
  lineIntersectionParameter
    (coordinates (cutGermPoint v a p h)) (coordinates (cutGermPoint v a p ((cutNormalType v a S).other h)))
    (coordinates (cutGermPoint v a q j)) (coordinates (cutGermPoint v a q ((cutNormalType v a T).other j)))

/-- At a shared endpoint of the two clips, the saving is uniform over
the choice of the parametrizations of those clips. -/
def PreviousClippedSaving (B : PositionedRegularCut v a) (g : G) (i : Bool) (f : CoverCell v 1 3)
    (z : CosetCover v 1) (bound : ℝ) : Prop :=
  ∀ (left : ClippedOrbitFaceArc B g i 0 f) (right : ClippedOrbitFaceArc B g i (-1) f)
    (r s : Bool), left.endpoint r = z → right.endpoint s = z → bound < left.cornerSaving right r s

set_option maxHeartbeats 2300000 in
/-- Three located face points bound the saving for every representation
of the two clipped pieces with that joint. -/
theorem PositionedRegularCut.previous_clipped_saving_of_located_points
    (B : PositionedRegularCut v a) (g : G) (i : Bool) (f : CoverCell v 1 3)
    (z x y : CosetCover v 1)
    (leftImage : x ∈ clippedShoreBoundary (B.geometricSideOrbit g i) 0 ∩ range (f.realization (by decide)))
    (rightImage : y ∈ clippedShoreBoundary (B.geometricSideOrbit g i) (-1) ∩ range (f.realization (by decide)))
    (X Z Y : ℍ) {bound : ℝ}
    (chartJoint : coordinates Z = faceCoordinates f.base z.1.val)
    (chartLeft : coordinates X = faceCoordinates f.base x.1.val)
    (chartRight : coordinates Y = faceCoordinates f.base y.1.val)
    (saving : bound < min (dist X Z) (min (dist Z Y) (dist X Z + dist Z Y - dist X Y))) :
    PreviousClippedSaving B g i f z bound := by
  intro left right b c leftEnd rightEnd
  rw [left.image_eq] at leftImage
  rw [right.image_eq] at rightImage
  obtain ⟨u, hu, atU⟩ := leftImage
  obtain ⟨w, hw, atW⟩ := rightImage
  have leftChart : coordinates (left.idealEndpoint b) = faceCoordinates f.base (left.endpoint b).1.val := by
    cases b <;> exact coordinates_faceIdealPoint _ _ _
  have rightChart : coordinates (right.idealEndpoint c) = faceCoordinates f.base (right.endpoint c).1.val := by
    cases c <;> exact coordinates_faceIdealPoint _ _ _
  have jointL : coordinates Z = coordinates (left.idealEndpoint b) := by
    rw [leftChart, leftEnd]
    exact chartJoint
  have jointR : coordinates Z = coordinates (right.idealEndpoint c) := by
    rw [rightChart, rightEnd]
    exact chartJoint
  change left.point u = x at atU
  change right.point w = y at atW
  exact left.cornerSaving_gt_of_located_points right b c X Y Z saving jointL jointR hu hw
    (by rw [atU]; exact chartLeft) (by rw [atW]; exact chartRight)

section Clip

variable {P Q : Set (V × Geometry.Schreier.Vertex (1 : G))}

set_option maxHeartbeats 4900000 in
/-- If the short points are clear of the two outer boundaries, the
signs at a transverse joint locate one probe from each chord in the
neighboring clipped pieces. -/
theorem PositionedRegularCut.previous_clipped_saving_of_contact_probes
    (B : PositionedRegularCut v a) (g : G) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ n, closure (B.geometricSideOrbit g i (n + 2)) ⊆ B.geometricSideOrbit g i n)
    {p : CutEdge v 1 P → EdgePosition} {q : CutEdge v 1 Q → EdgePosition}
    {f : CoverCell v 1 3} (h : CutGerm v 1 P) (j : CutGerm v 1 Q) (hf : h.face = f) (jf : j.face = f)
    (atZero : B.geometricSideOrbit g i 0 = cutGeodesicSide v 1 p i)
    (atPrevious : B.geometricSideOrbit g i (-1) = cutGeodesicSide v 1 q i) {bound : ℝ}
    (cross : ChordsCross (cutGermPoint v 1 p h) (cutGermPoint v 1 p ((cutNormalType v 1 P).other h))
      (cutGermPoint v 1 q j) (cutGermPoint v 1 q ((cutNormalType v 1 Q).other j)))
    (probes : ∀ l r : Bool, Nonempty (ChordCornerProbes
      (cutGermPoint v 1 p h) (cutGermPoint v 1 p ((cutNormalType v 1 P).other h))
      (cutGermPoint v 1 q j) (cutGermPoint v 1 q ((cutNormalType v 1 Q).other j)) l r bound))
    (outer : ∀ b : Bool,
      f.realization (by decide) (cutGermContactProbe p h hf (cutGermIntersectionParameter p q h j) b) ∉
        closure (B.geometricSideOrbit g i 1) ∧
      f.realization (by decide) (cutGermContactProbe q j jf (cutGermIntersectionParameter q p j h) b) ∈
        B.geometricSideOrbit g i (-2)) :
    ∃ z, z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) 0 ∧
      z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) (-1) ∧
      z ∈ range (f.realization (by decide)) ∧ PreviousClippedSaving B g i f z bound := by
  let D := B.geometricSideOrbit g i
  let F := f.realization (by decide)
  let r := cutGermIntersectionParameter p q h j
  let s := cutGermIntersectionParameter q p j h
  let xJ := cutGermFacePoint p h hf (chordParameter r)
  let yJ := cutGermFacePoint q j jf (chordParameter s)
  let z := F xJ
  obtain ⟨initial⟩ := probes false false
  have parameter : initial.leftParam = r ∧ initial.rightParam = s := initial.parameters_eq_of_cross cross
  have rSmall : r ∈ Ioo 0 (1 / 2) := parameter.1 ▸ initial.leftParam_small
  have sSmall : s ∈ Ioo 0 (1 / 2) := parameter.2 ▸ initial.rightParam_small
  have rMem : r ∈ Icc 0 1 := ⟨rSmall.1.le, rSmall.2.le.trans (by norm_num)⟩
  have sMem : s ∈ Icc 0 1 := ⟨sSmall.1.le, sSmall.2.le.trans (by norm_num)⟩
  have xJCoord : faceCoordinates f.base xJ.val =
      blend r (coordinates (cutGermPoint v 1 p h))
        (coordinates (cutGermPoint v 1 p ((cutNormalType v 1 P).other h))) := by
    dsimp only [xJ]
    rw [faceCoordinates_cutGermFacePoint, chordParameter_value rMem]
  have yJCoord : faceCoordinates f.base yJ.val =
      blend s (coordinates (cutGermPoint v 1 q j))
        (coordinates (cutGermPoint v 1 q ((cutNormalType v 1 Q).other j))) := by
    dsimp only [yJ]
    rw [faceCoordinates_cutGermFacePoint, chordParameter_value sMem]
  have joint : xJ = yJ := by
    apply Subtype.ext
    apply faceCoordinates_injOn f.base xJ.property yJ.property
    rw [xJCoord, yJCoord, ← parameter.1, ← parameter.2]
    exact initial.joint_left.symm.trans initial.joint_right
  have leftBoundary (t : unitInterval) :
      F (cutGermFacePoint p h hf t) ∈ closure (D 0) \ D 0 := by
    change f.realization (by decide) _ ∈ closure (B.geometricSideOrbit g i 0) \ B.geometricSideOrbit g i 0
    rw [atZero, closure_cutGeodesicSide_sdiff_eq_trace p dim, realize_cutGermFacePoint]
    exact cutGermArc_mem_cutGeodesicTrace p h t
  have rightBoundary (t : unitInterval) :
      F (cutGermFacePoint q j jf t) ∈ closure (D (-1)) \ D (-1) := by
    change f.realization (by decide) _ ∈ closure (B.geometricSideOrbit g i (-1)) \ B.geometricSideOrbit g i (-1)
    rw [atPrevious, closure_cutGeodesicSide_sdiff_eq_trace q dim, realize_cutGermFacePoint]
    exact cutGermArc_mem_cutGeodesicTrace q j t
  have onZero : z ∈ closure (D 0) \ D 0 := leftBoundary (chordParameter r)
  have onPrevious : z ∈ closure (D (-1)) \ D (-1) := by
    change F xJ ∈ _
    rw [joint]
    exact rightBoundary (chordParameter s)
  have zeroNext : (-1 : ℤ) + 1 = 0 := by norm_num
  have both : z ∈ clippedShoreBoundary D (-1) ∩ clippedShoreBoundary D 0 := by
    simpa only [zeroNext] using mem_consecutive_clipped_boundaries D nested (-1)
      onPrevious (zeroNext.symm ▸ onZero)
  obtain ⟨l, leftSign⟩ := exists_contactProbe_mem_cutGeodesicSide p q h j hf jf cross rSmall joint i
  obtain ⟨k, rightSign⟩ := exists_contactProbe_mem_cutGeodesicSide q p j h jf hf cross.symm sSmall joint.symm (!i)
  let x := cutGermContactProbe p h hf r l
  let y := cutGermContactProbe q j jf s k
  have leftInPrevious : F x ∈ D (-1) := by
    change F x ∈ B.geometricSideOrbit g i (-1)
    rw [atPrevious]
    exact leftSign
  have rightOutsideZero : F y ∉ D 0 := by
    intro hit
    have inZero : F y ∈ cutGeodesicSide v 1 p i := by
      rw [← atZero]
      exact hit
    cases i
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 p) rightSign inZero
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 p) inZero rightSign
  have offInner : F x ∉ closure (D 1) := (outer l).1
  have inOuter : F y ∈ D (-2) := (outer k).2
  have leftClip : F x ∈ clippedShoreBoundary D 0 := by
    have onBoundary : F x ∈ closure (D 0) \ D 0 :=
      leftBoundary (chordParameter (contactProbeFactor l * r))
    rw [clippedShoreBoundary, zero_sub, zero_add]
    exact ⟨onBoundary, subset_closure leftInPrevious, fun h => offInner (subset_closure h)⟩
  have rightClip : F y ∈ clippedShoreBoundary D (-1) := by
    have onBoundary : F y ∈ closure (D (-1)) \ D (-1) :=
      rightBoundary (chordParameter (contactProbeFactor k * s))
    rw [clippedShoreBoundary, zeroNext, show (-1 : ℤ) - 1 = -2 by norm_num]
    exact ⟨onBoundary, subset_closure inOuter, rightOutsideZero⟩
  obtain ⟨probe⟩ := probes l k
  have exactParams : probe.leftParam = r ∧ probe.rightParam = s := probe.parameters_eq_of_cross cross
  have chartJoint : coordinates probe.joint = faceCoordinates f.base z.1.val := by
    change coordinates probe.joint = faceCoordinates f.base xJ.val
    rw [xJCoord, ← exactParams.1]
    exact probe.joint_left
  have chartLeft : coordinates probe.leftPoint = faceCoordinates f.base (F x).1.val := by
    change coordinates probe.leftPoint = faceCoordinates f.base (cutGermContactProbe p h hf r l).val
    rw [faceCoordinates_contactProbe p h hf rSmall, ← exactParams.1]
    exact probe.on_left
  have chartRight : coordinates probe.rightPoint = faceCoordinates f.base (F y).1.val := by
    change coordinates probe.rightPoint = faceCoordinates f.base (cutGermContactProbe q j jf s k).val
    rw [faceCoordinates_contactProbe q j jf sSmall, ← exactParams.2]
    exact probe.on_right
  exact ⟨z, both.2, both.1, ⟨xJ, rfl⟩,
    B.previous_clipped_saving_of_located_points g i f z (F x) (F y)
      ⟨leftClip, ⟨x, rfl⟩⟩ ⟨rightClip, ⟨y, rfl⟩⟩
      probe.leftPoint probe.joint probe.rightPoint chartJoint chartLeft chartRight probe.saving⟩

end Clip


end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.ChordCornerProbes.parameters_eq_of_cross
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_contactProbe_mem_cutGeodesicSide


#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PositionedRegularCut.previous_clipped_saving_of_contact_probes
