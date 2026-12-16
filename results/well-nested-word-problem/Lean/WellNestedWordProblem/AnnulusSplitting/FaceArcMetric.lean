import WellNestedWordProblem.AnnulusSplitting.FragmentSubarcLength
import WellNestedWordProblem.AnnulusSplitting.OrbitFaceArcs
import WellNestedWordProblem.AnnulusSplitting.PositionedCrossing

/-! Read the clipped arcs in the same ideal triangle chart as the
endpoints of a replacement normal pattern. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped UpperHalfPlane ENNReal

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFaceArcMetric {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}
variable {A : PositionedRegularCut v a} {i : Bool} {n : ℤ} {f : CoverCell v 1 3}

/-- The point of the ideal triangle with given valid affine coordinates. -/
def faceIdealPoint (f : Cell K 3) (x : V → ℝ) (valid : InTriangle (faceCoordinates f x)) : ℍ :=
  Projective.point _ valid.finite valid.quadratic_pos

omit [Fintype V] [DecidableEq V] in
theorem coordinates_faceIdealPoint (f : Cell K 3) (x : V → ℝ) (valid : InTriangle (faceCoordinates f x)) :
    coordinates (faceIdealPoint f x valid) = faceCoordinates f x :=
  coordinates_point _ _ _ valid.unit

/-- The chart for a cut germ uses its affine parameter in its own face. -/
theorem coordinates_cutGermIdealArc {b : G} {S : Set (V × Geometry.Schreier.Vertex b)}
    (p : CutEdge v b S → EdgePosition) (h : CutGerm v b S) (t : unitInterval) :
    coordinates (cutGermIdealArc p h t) = faceCoordinates h.face.base (cutGermArc p h t).1.val := by
  let q := fun e => cutCoordinate v b e (p e)
  unfold cutGermIdealArc
  exact (coordinates_chordPoint (idealPoint_inTriangle q h)
    (idealPoint_inTriangle q ((cutNormalType v b S).other h)) t).trans
      (realizeArc_projective_coordinates q h t).symm

/-- Reversing a cut germ reflects the affine parameter. -/
theorem cutGermArc_other {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S)
    (t : unitInterval) :
    cutGermArc p ((cutNormalType v a S).other h) t = cutGermArc p h (unitInterval.symm t) := by
  let N := cutNormalType v a S
  let q := projectivePositions (fun e => cutCoordinate v a e (p e))
  obtain ⟨x, y, oldPath⟩ := N.exists_realizeArc_eq_realization_simplexPath q h
  obtain ⟨u, w, newPath⟩ := N.exists_realizeArc_eq_realization_simplexPath q (N.other h)
  have coord (k : V) :
      (N.realizeArc q (N.other h) t).1.val k =
        (N.realizeArc q h (unitInterval.symm t)).1.val k := by
    rw [N.realizeArc_coord, N.realizeArc_coord, N.other_other, unitInterval.coe_symm_eq]
    ring
  have same : (simplexPath u w t).val = (simplexPath x y (unitInterval.symm t)).val := by
    funext k
    rw [← newPath t, ← oldPath (unitInterval.symm t)] at coord
    exact coord k
  have realization_eq (c d : CoverCell v a 3) (s : simplex c.base.val) (r : simplex d.base.val)
      (face : c = d) (same : s.val = r.val) : c.realization (by decide) s = d.realization (by decide) r := by
    subst d
    rw [Subtype.ext same]
  exact (newPath t).symm.trans ((realization_eq _ _ _ _ (N.other_face h) same).trans
    (oldPath (unitInterval.symm t)))

/-- Reversing a germ yields the same hyperbolic point after
reflecting the affine parameter. -/
theorem cutGermIdealArc_other {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S)
    (t : unitInterval) :
    cutGermIdealArc p ((cutNormalType v a S).other h) t =
      cutGermIdealArc p h (unitInterval.symm t) := by
  apply coordinates_injective
  simp only [coordinates_cutGermIdealArc, (cutNormalType v a S).other_face h, cutGermArc_other]

/-- The reflected parameter interval has the same length in the
opposite orientation. -/
theorem cutGermLengthMeasure_Icc_other {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S)
    {s t : unitInterval} (ordered : s ≤ t) :
    cutGermLengthMeasure p ((cutNormalType v a S).other h) (Icc (unitInterval.symm t) (unitInterval.symm s)) =
      cutGermLengthMeasure p h (Icc s t) := by
  have reverseOrdered : unitInterval.symm t ≤ unitInterval.symm s :=
    sub_le_sub_left (show (s : ℝ) ≤ (t : ℝ) from ordered) 1
  rw [cutGermLengthMeasure_Icc _ _ reverseOrdered, cutGermLengthMeasure_Icc _ _ ordered,
    cutGermIdealArc_other, cutGermIdealArc_other, unitInterval.symm_symm, unitInterval.symm_symm, dist_comm]


namespace ClippedOrbitFaceArc

variable (B : ClippedOrbitFaceArc A g i n f)

set_option maxHeartbeats 1800000 in
/-- The affine parametrization carried by a clipped piece is the
parametrization of its original oriented cut germ. -/
theorem exists_cutGerm :
    ∃ h : CutGerm v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore),
      h.face = f ∧ ∀ t : unitInterval, B.point t = cutGermArc (A.orbitCutPositions g n) h t := by
  let S := translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore
  let p := A.orbitCutPositions g n
  let N := cutNormalType v 1 S
  let q := projectivePositions (fun e => cutCoordinate v 1 e (p e))
  obtain ⟨e, start, atStart⟩ := B.start_mark
  obtain ⟨d, finish, atFinish⟩ := B.finish_mark
  let h : CutGerm v 1 S := ⟨(e, f), atStart⟩
  have startAt (x y : simplex f.base.val) :
      f.realization (by decide) (simplexPath x y 0) = f.realization (by decide) x :=
    congrArg (f.realization (by decide)) (Path.source (simplexPath x y))
  have finishAt (x y : simplex f.base.val) :
      f.realization (by decide) (simplexPath x y 1) = f.realization (by decide) y :=
    congrArg (f.realization (by decide)) (Path.target (simplexPath x y))
  have different : d ≠ e := by
    intro eq
    have atZero := startAt B.start B.finish
    have atOne := finishAt B.start B.finish
    have same : B.point 0 = B.point 1 :=
      atZero.trans (start.trans ((congrArg (cutEdgePoint p) eq.symm).trans (finish.symm.trans atOne.symm)))
    exact zero_ne_one (B.injective_arc same)
  have other : d = (N.other h).vertex :=
    cutEdge_unique_other v 1 S atStart atFinish (N.other_incidence h) different
      (fun eq => N.other_edge h (congrArg N.edge eq))
  have hStart : cutGermArc p h 0 = f.realization (by decide) B.start :=
    (Path.source (N.realizeArc q h)).trans ((geodesicVertex_eq_liftedEdgePoint v p e).trans start.symm)
  have hFinish : cutGermArc p h 1 = f.realization (by decide) B.finish :=
    (Path.target (N.realizeArc q h)).trans
      ((geodesicVertex_eq_liftedEdgePoint v p (N.other h).vertex).trans
        ((congrArg (cutEdgePoint p) other.symm).trans finish.symm))
  obtain ⟨x, y, repr⟩ := N.exists_realizeArc_eq_realization_simplexPath q h
  have coordInj : Function.Injective (f.realization (by decide)) := by
    intro u w same
    exact Subtype.ext (congrArg (fun z : CosetCover v (1 : G) => z.1.val) same)
  have ex : x = B.start :=
    coordInj ((startAt x y).symm.trans ((repr 0).trans hStart))
  have ey : y = B.finish :=
    coordInj ((finishAt x y).symm.trans ((repr 1).trans hFinish))
  refine ⟨h, rfl, fun t => ?_⟩
  have eq := repr t
  change f.realization (by decide) (simplexPath x y t) = cutGermArc p h t at eq
  rw [ex, ey] at eq
  exact eq

set_option maxHeartbeats 1200000 in
/-- Every point of a clipped piece is in the domain of the ideal chart. -/
theorem point_inTriangle (t : unitInterval) : InTriangle (faceCoordinates f.base (B.point t).1.val) := by
  obtain ⟨h, face, repr⟩ := B.exists_cutGerm
  have eq := coordinates_cutGermIdealArc (A.orbitCutPositions g n) h t
  rw [face, ← repr t] at eq
  rw [← eq, cutGermIdealArc, coordinates_chordPoint]
  exact blend_mem (idealPoint_inTriangle _ h) (idealPoint_inTriangle _ ((cutNormalType v 1 _).other h))
    t.property

/-- Hyperbolic length of the part of the original segment in the fragment. -/
def hyperbolicLength : ℝ :=
  dist (faceIdealPoint f.base (B.point B.lo).1.val (B.point_inTriangle B.lo))
    (faceIdealPoint f.base (B.point B.hi).1.val (B.point_inTriangle B.hi))

theorem hyperbolicLength_pos : 0 < B.hyperbolicLength := by
  apply dist_pos.mpr
  intro equal
  have coords := congrArg coordinates equal
  rw [coordinates_faceIdealPoint, coordinates_faceIdealPoint] at coords
  let x := simplexPath B.start B.finish B.lo
  let y := simplexPath B.start B.finish B.hi
  have eq : x = y :=
    Subtype.ext (faceCoordinates_injOn f.base x.property y.property coords)
  exact B.ordered.ne (B.injective_arc (congrArg (f.realization (by decide)) eq))

/-- The chart distance agrees with the length measure of the exact
parameter interval of the original cut germ. -/
theorem exists_cutGerm_lengthMeasure :
    ∃ h : CutGerm v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore),
      h.face = f ∧ (∀ t : unitInterval, B.point t = cutGermArc (A.orbitCutPositions g n) h t) ∧
      cutGermLengthMeasure (A.orbitCutPositions g n) h (Icc B.lo B.hi) = ENNReal.ofReal B.hyperbolicLength := by
  obtain ⟨h, face, repr⟩ := B.exists_cutGerm
  refine ⟨h, face, repr, ?_⟩
  have chart (t : unitInterval) :
      faceIdealPoint f.base (B.point t).1.val (B.point_inTriangle t) =
        cutGermIdealArc (A.orbitCutPositions g n) h t := by
    apply coordinates_injective
    rw [coordinates_faceIdealPoint, coordinates_cutGermIdealArc, face, ← repr t]
  rw [cutGermLengthMeasure_Icc _ _ B.ordered.le, hyperbolicLength, chart, chart]

end ClippedOrbitFaceArc

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
