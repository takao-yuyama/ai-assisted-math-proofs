import WellNestedWordProblem.AnnulusSplitting.ContactProbeLocation

/-! The intersections and the metric charts of transverse chords
vary continuously with the positions of the markers. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set Filter
open scoped Topology UpperHalfPlane

noncomputable section

theorem continuousAt_chartPoint_of_inTriangle {p : ℝ → Coordinates} (hp : ContinuousAt p 0)
    (inside : InTriangle (p 0)) : ContinuousAt (fun t => chartPoint (p t)) 0 := by
  let divisor (t : ℝ) := (p t).1 + (p t).2.1
  have divCont : ContinuousAt divisor 0 := hp.fst.add hp.snd.fst
  have quadCont : ContinuousAt (fun t => quadratic (p t)) 0 := by
    unfold quadratic
    exact (hp.fst.mul hp.snd.fst).add (divCont.mul hp.snd.snd)
  have regular : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < divisor t ∧ 0 < quadratic (p t) :=
    (divCont.tendsto.eventually (eventually_gt_nhds inside.finite)).and
      (quadCont.tendsto.eventually (eventually_gt_nhds inside.quadratic_pos))
  have reCont : ContinuousAt (fun t => (p t).2.1 / divisor t) 0 :=
    hp.snd.fst.div divCont inside.finite.ne'
  have imCont : ContinuousAt (fun t => Real.sqrt (quadratic (p t)) / divisor t) 0 :=
    (Real.continuous_sqrt.continuousAt.comp quadCont).div divCont inside.finite.ne'
  have chart : ContinuousAt (fun t => Complex.ofReal ((p t).2.1 / divisor t) +
      Complex.ofReal (Real.sqrt (quadratic (p t)) / divisor t) * Complex.I) 0 :=
    (Complex.continuous_ofReal.continuousAt.comp reCont).add
      ((Complex.continuous_ofReal.continuousAt.comp imCont).mul continuousAt_const)
  apply UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
  apply chart.congr
  filter_upwards [regular] with t valid
  change _ = (chartPoint (p t) : ℂ)
  rw [chartPoint, dite_eq_left valid]
  change _ = Complex.mk _ _
  rw [Complex.mk_eq_add_mul_I]

private theorem continuousAt_determinant {a b c : ℝ → Coordinates}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0) :
    ContinuousAt (fun t => determinant (a t) (b t) (c t)) 0 := by
  unfold determinant
  exact ((ha.fst.mul ((hb.snd.fst.mul hc.snd.snd).sub (hb.snd.snd.mul hc.snd.fst))).sub
    (ha.snd.fst.mul ((hb.fst.mul hc.snd.snd).sub (hb.snd.snd.mul hc.fst)))).add
      (ha.snd.snd.mul ((hb.fst.mul hc.snd.fst).sub (hb.snd.fst.mul hc.fst)))

theorem continuousAt_lineIntersectionParameter_of_cross {a b c d : ℝ → ℍ}
    (ha : ContinuousAt (fun t => coordinates (a t)) 0) (hb : ContinuousAt (fun t => coordinates (b t)) 0)
    (hc : ContinuousAt (fun t => coordinates (c t)) 0) (hd : ContinuousAt (fun t => coordinates (d t)) 0)
    (cross : ChordsCross (a 0) (b 0) (c 0) (d 0)) :
    ContinuousAt (fun t => lineIntersectionParameter (coordinates (a t)) (coordinates (b t))
      (coordinates (c t)) (coordinates (d t))) 0 := by
  unfold lineIntersectionParameter
  have num := continuousAt_determinant hc hd ha
  have far := continuousAt_determinant hc hd hb
  apply num.div (num.sub far)
  intro eq
  have neg := cross.2
  unfold chordSideProduct at neg
  change determinant (coordinates (c 0)) (coordinates (d 0)) (coordinates (a 0)) -
     determinant (coordinates (c 0)) (coordinates (d 0)) (coordinates (b 0)) = 0 at eq
  rw [sub_eq_zero.mp eq] at neg
  exact neg.not_ge (mul_self_nonneg _)

theorem eventually_chordsCross_of_continuousAt_coordinates {a b c d : ℝ → ℍ}
    (ha : ContinuousAt (fun t => coordinates (a t)) 0) (hb : ContinuousAt (fun t => coordinates (b t)) 0)
    (hc : ContinuousAt (fun t => coordinates (c t)) 0) (hd : ContinuousAt (fun t => coordinates (d t)) 0)
    (cross : ChordsCross (a 0) (b 0) (c 0) (d 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ChordsCross (a t) (b t) (c t) (d t) := by
  have left : ContinuousAt (fun t => chordSideProduct (a t) (b t) (c t) (d t)) 0 :=
    (continuousAt_determinant ha hb hc).mul (continuousAt_determinant ha hb hd)
  have right : ContinuousAt (fun t => chordSideProduct (c t) (d t) (a t) (b t)) 0 :=
    (continuousAt_determinant hc hd ha).mul (continuousAt_determinant hc hd hb)
  exact (left.tendsto.eventually (eventually_lt_nhds cross.1)).and
    (right.tendsto.eventually (eventually_lt_nhds cross.2))

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped Topology UpperHalfPlane

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTransverseChordContinuity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S T : Set (V × Geometry.Schreier.Vertex a)}

omit [DecidableEq V] in
private theorem continuousAt_faceCoordinates (f : Cell K 3) {x : ℝ → simplex f.val}
    (hx : ContinuousAt x 0) : ContinuousAt (fun t => faceCoordinates f (x t).val) 0 := by
  have coord (w : V) : ContinuousAt (fun t => (x t).val w) 0 :=
    ((continuous_apply w).comp continuous_subtype_val).continuousAt.comp hx
  exact (coord _).prodMk ((coord _).prodMk (coord _))

private theorem continuousAt_cutGermPoint_coordinates {p : ℝ → CutEdge v a S → EdgePosition}
    (moving : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val)) (h : CutGerm v a S) :
    ContinuousAt (fun t => coordinates (cutGermPoint v a (p t) h)) 0 := by
  have face := continuousAt_cutGermFacePoint moving h rfl (u := fun _ => 0) (t₀ := 0) continuousAt_const
  have hc := continuousAt_faceCoordinates h.face.base face
  apply hc.congr
  exact Eventually.of_forall fun t => by
    change faceCoordinates h.face.base (cutGermFacePoint (p t) h rfl 0).val =
      coordinates (cutGermPoint v a (p t) h)
    rw [faceCoordinates_cutGermFacePoint]
    simp [blend]

set_option maxHeartbeats 800000 in
/-- The ideal points on an affine cut arc move continuously with its
edge coordinates and its parameter. -/
theorem continuousAt_cutGermIdealArc_of_moving {p : ℝ → CutEdge v a S → EdgePosition}
    (moving : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val))
    (h : CutGerm v a S) {r : ℝ → unitInterval} (hr : ContinuousAt r 0) :
    ContinuousAt (fun t => cutGermIdealArc (p t) h (r t)) 0 := by
  let c (t : ℝ) := faceCoordinates h.face.base (cutGermFacePoint (p t) h rfl (r t)).val
  have hc : ContinuousAt c 0 :=
    continuousAt_faceCoordinates h.face.base (continuousAt_cutGermFacePoint moving h rfl hr)
  have inTriangle (t : ℝ) : InTriangle (c t) := by
    dsimp only [c]
    rw [faceCoordinates_cutGermFacePoint]
    let N := cutNormalType v a S
    let position (e : CutEdge v a S) := cutCoordinate v a e (p t e)
    have first : InTriangle (coordinates (cutGermPoint v a (p t) h)) :=
      idealPoint_inTriangle (s := N) position h
    have second : InTriangle (coordinates (cutGermPoint v a (p t) (N.other h))) :=
      idealPoint_inTriangle (s := N) position (N.other h)
    exact blend_mem first second (r t).property
  have chart : ContinuousAt (fun t => chartPoint (c t)) 0 :=
    continuousAt_chartPoint_of_inTriangle hc (inTriangle 0)
  apply chart.congr
  exact Eventually.of_forall fun t => by
    change chartPoint (c t) = cutGermIdealArc (p t) h (r t)
    apply coordinates_injective
    rw [chartPoint_of_inTriangle _ (inTriangle t), coordinates_cutGermIdealArc]
    exact coordinates_point _ _ _ (inTriangle t).unit

/-- The metric point on a cut germ has the coordinates of the same point
in the simplex chart. -/
theorem coordinates_cutGermIdealArc_eq_facePoint {f : CoverCell v a 3}
    (p : CutEdge v a S → EdgePosition) (h : CutGerm v a S) (hf : h.face = f)
    (u : unitInterval) :
    coordinates (cutGermIdealArc p h u) = faceCoordinates f.base (cutGermFacePoint p h hf u).val := by
  subst f
  exact coordinates_cutGermIdealArc p h u

/-- An initially transverse pair stays transverse, and both of its
canonical affine intersection parameters are continuous. -/
theorem moving_cutGerm_transverse_meeting
    {p : ℝ → CutEdge v a S → EdgePosition} {q : ℝ → CutEdge v a T → EdgePosition}
    (movingP : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val))
    (movingQ : ∀ e, Continuous (fun t => (cutCoordinate v a e (q t e)).val))
    (h : CutGerm v a S) (j : CutGerm v a T)
    (cross : ChordsCross (cutGermPoint v a (p 0) h) (cutGermPoint v a (p 0) ((cutNormalType v a S).other h))
      (cutGermPoint v a (q 0) j) (cutGermPoint v a (q 0) ((cutNormalType v a T).other j))) :
    ContinuousAt (fun t => cutGermIntersectionParameter (p t) (q t) h j) 0 ∧
    ContinuousAt (fun t => cutGermIntersectionParameter (q t) (p t) j h) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ChordsCross (cutGermPoint v a (p t) h)
      (cutGermPoint v a (p t) ((cutNormalType v a S).other h)) (cutGermPoint v a (q t) j)
      (cutGermPoint v a (q t) ((cutNormalType v a T).other j)) := by
  have h₀ := continuousAt_cutGermPoint_coordinates movingP h
  have h₁ := continuousAt_cutGermPoint_coordinates movingP ((cutNormalType v a S).other h)
  have j₀ := continuousAt_cutGermPoint_coordinates movingQ j
  have j₁ := continuousAt_cutGermPoint_coordinates movingQ ((cutNormalType v a T).other j)
  exact ⟨continuousAt_lineIntersectionParameter_of_cross h₀ h₁ j₀ j₁ cross,
    continuousAt_lineIntersectionParameter_of_cross j₀ j₁ h₀ h₁ cross.symm,
    eventually_chordsCross_of_continuousAt_coordinates h₀ h₁ j₀ j₁ cross⟩

/-- The determinant parameters of a transverse pair describe the same
point of the simplex in both affine charts. -/
theorem cutGermFacePoints_eq_at_transverse_intersection {p : CutEdge v a S → EdgePosition}
    {q : CutEdge v a T → EdgePosition} {f : CoverCell v a 3}
    (h : CutGerm v a S) (j : CutGerm v a T) (hf : h.face = f) (jf : j.face = f)
    (cross : ChordsCross (cutGermPoint v a p h) (cutGermPoint v a p ((cutNormalType v a S).other h))
      (cutGermPoint v a q j) (cutGermPoint v a q ((cutNormalType v a T).other j))) :
    let r := cutGermIntersectionParameter p q h j
    let s := cutGermIntersectionParameter q p j h
    r ∈ Ioo 0 1 ∧ s ∈ Ioo 0 1 ∧
      cutGermFacePoint p h hf (chordParameter r) = cutGermFacePoint q j jf (chordParameter s) := by
  obtain ⟨hr, hs, meet⟩ := lineIntersectionParameters_of_opposite_sides _ _ _ _
    (total_coordinates _) (total_coordinates _) (total_coordinates _) (total_coordinates _) cross.1 cross.2
  dsimp only
  refine ⟨hr, hs, Subtype.ext ?_⟩
  apply faceCoordinates_injOn f.base
    (cutGermFacePoint p h hf (chordParameter _)).property (cutGermFacePoint q j jf (chordParameter _)).property
  rw [faceCoordinates_cutGermFacePoint, faceCoordinates_cutGermFacePoint,
    chordParameter_value (Ioo_subset_Icc_self hr), chordParameter_value (Ioo_subset_Icc_self hs)]
  exact meet

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.moving_cutGerm_transverse_meeting
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.continuousAt_cutGermIdealArc_of_moving

