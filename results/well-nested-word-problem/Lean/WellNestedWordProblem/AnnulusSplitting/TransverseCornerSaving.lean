import WellNestedWordProblem.AnnulusSplitting.TransverseChordContinuity

/-! The positive length saved at an existing transverse corner
persists as the two chords move. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Filter
open scoped UpperHalfPlane Topology

/-- If a corner is initially strict, the lengths of the two adjacent
subarcs and their triangle defect all remain above the variation of
a continuous cost, with a strictly positive margin. -/
theorem eventually_corner_saving_gt_continuous_cost
    {x y z : ℝ → ℍ} (hx : ContinuousAt x 0) (hy : ContinuousAt y 0) (hz : ContinuousAt z 0)
    (corner : NoncollinearAt (x 0) (y 0) (z 0))
    {cost : ℝ → ℝ} (hc : ContinuousAt cost 0) :
    ∃ margin > 0, ∀ᶠ t in 𝓝 (0 : ℝ), cost t - cost 0 + margin <
      min (dist (x t) (y t)) (min (dist (y t) (z t))
        (dist (x t) (y t) + dist (y t) (z t) - dist (x t) (z t))) := by
  let saving (t : ℝ) := min (dist (x t) (y t)) (min (dist (y t) (z t))
    (dist (x t) (y t) + dist (y t) (z t) - dist (x t) (z t)))
  have strict := dist_lt_dist_add_of_noncollinear _ _ _ corner
  have xy : x 0 ≠ y 0 := by
    intro eq
    simp [eq] at strict
  have yz : y 0 ≠ z 0 := by
    intro eq
    simp [eq] at strict
  have positive : 0 < saving 0 :=
    lt_min (dist_pos.mpr xy) (lt_min (dist_pos.mpr yz) (sub_pos.mpr strict))
  have cs : ContinuousAt saving 0 :=
    (hx.dist hy).min ((hy.dist hz).min (((hx.dist hy).add (hy.dist hz)).sub (hx.dist hz)))
  let margin := saving 0 / 2
  have marginPos : 0 < margin := half_pos positive
  have initial : cost 0 - cost 0 + margin < saving 0 := by
    rw [sub_self, zero_add]
    exact half_lt_self positive
  refine ⟨margin, marginPos, ?_⟩
  exact ((hc.sub continuousAt_const).add continuousAt_const).eventually_lt cs initial

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped UpperHalfPlane Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTransverseCornerSaving {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S T : Set (V × Geometry.Schreier.Vertex a)}

set_option maxHeartbeats 1000000 in
/-- Two fixed parameters away from the original transverse intersection
give a corner saving that dominates the increase of any continuous cost
after a small perturbation. The joint uses the first chord's canonical
intersection parameter. -/
theorem eventually_transverse_cutGerm_corner_saving_gt
    {p : ℝ → CutEdge v a S → EdgePosition} {q : ℝ → CutEdge v a T → EdgePosition}
    (movingP : ∀ e, Continuous (fun t => (cutCoordinate v a e (p t e)).val))
    (movingQ : ∀ e, Continuous (fun t => (cutCoordinate v a e (q t e)).val))
    {f : CoverCell v a 3} (h : CutGerm v a S) (j : CutGerm v a T)
    (hf : h.face = f) (jf : j.face = f)
    (cross : ChordsCross (cutGermPoint v a (p 0) h)
      (cutGermPoint v a (p 0) ((cutNormalType v a S).other h)) (cutGermPoint v a (q 0) j)
      (cutGermPoint v a (q 0) ((cutNormalType v a T).other j)))
    (u w : unitInterval)
    (apartU : chordParameter (cutGermIntersectionParameter (p 0) (q 0) h j) ≠ u)
    (apartW : w ≠ chordParameter (cutGermIntersectionParameter (q 0) (p 0) j h))
    {cost : ℝ → ℝ} (hc : ContinuousAt cost 0) :
    let r (t : ℝ) := chordParameter (cutGermIntersectionParameter (p t) (q t) h j)
    let X (t : ℝ) := cutGermIdealArc (p t) h u
    let J (t : ℝ) := cutGermIdealArc (p t) h (r t)
    let Y (t : ℝ) := cutGermIdealArc (q t) j w
    ∃ margin > 0, ∀ᶠ t in 𝓝 (0 : ℝ), cost t - cost 0 + margin <
      min (dist (X t) (J t)) (min (dist (J t) (Y t))
        (dist (X t) (J t) + dist (J t) (Y t) - dist (X t) (Y t))) := by
  intro r X J Y
  let s := chordParameter (cutGermIntersectionParameter (q 0) (p 0) j h)
  have ⟨_, _, meets⟩ := cutGermFacePoints_eq_at_transverse_intersection h j hf jf cross
  have ⟨hr, _, _⟩ := moving_cutGerm_transverse_meeting movingP movingQ h j cross
  have cs : Continuous chordParameter := continuous_projIcc
  have hx : ContinuousAt X 0 := continuousAt_cutGermIdealArc_of_moving movingP h continuousAt_const
  have hj : ContinuousAt J 0 := continuousAt_cutGermIdealArc_of_moving movingP h (cs.continuousAt.comp hr)
  have hy : ContinuousAt Y 0 := continuousAt_cutGermIdealArc_of_moving movingQ j continuousAt_const
  have turning : NoncollinearAt (X 0) (J 0) (Y 0) := by
    obtain ⟨_, _, _, _, _, det⟩ := cross.exists_transverse_meeting
    have onH (l : unitInterval) := (coordinates_cutGermIdealArc_eq_facePoint (p 0) h hf l).trans
      (faceCoordinates_cutGermFacePoint (p 0) h hf l)
    have onJ (l : unitInterval) := (coordinates_cutGermIdealArc_eq_facePoint (q 0) j jf l).trans
      (faceCoordinates_cutGermFacePoint (q 0) j jf l)
    have both : coordinates (J 0) = coordinates (cutGermIdealArc (q 0) j s) := by
      dsimp only [J]
      rw [coordinates_cutGermIdealArc_eq_facePoint (p 0) h hf,
        coordinates_cutGermIdealArc_eq_facePoint (q 0) j jf, meets]
    exact noncollinearAt_of_transverse_subarc _ _ _ _ _ _ _
      (onH u) (onH (r 0)) (both.trans (onJ s)) (onJ w)
      (fun eq => apartU (Subtype.ext eq)) (fun eq => apartW (Subtype.ext eq)) det
  exact eventually_corner_saving_gt_continuous_cost hx hj hy turning hc

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_transverse_cutGerm_corner_saving_gt
