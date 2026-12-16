import WellNestedWordProblem.AnnulusSplitting.AffineSideContact
import WellNestedWordProblem.AnnulusSplitting.HyperbolicCornerVariation

/-! At a transverse joint the sign in the other face is opposite on
the two sides of the intersection. Once the probes have been located
on the clipped pieces, their length saving applies to the full corner. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped UpperHalfPlane

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusClippedContactProbes {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

/-- A nonconstant affine face level has opposite signs on the two
sides of its zero on a straight chord. -/
theorem opposite_cutFaceLevel_at_parameters
    {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)
    (f : CoverCell v a 3) (x y : simplex f.base.val)
    {lo joint hi : unitInterval} (before : lo < joint) (after : joint < hi)
    (zero : cutFaceLevel v a p f (simplexPath x y joint) = 0)
    (different : cutFaceLevel v a p f y ≠ cutFaceLevel v a p f x) :
    let level (t : unitInterval) := cutFaceLevel v a p f (simplexPath x y t)
    (level lo < 0 ∧ 0 < level hi) ∨ (0 < level lo ∧ level hi < 0) := by
  let slope := cutFaceLevel v a p f y - cutFaceLevel v a p f x
  have linear (t : unitInterval) :
      cutFaceLevel v a p f (simplexPath x y t) = ((t : ℝ) - (joint : ℝ)) * slope := by
    rw [cutFaceLevel_simplexPath]
    rw [cutFaceLevel_simplexPath] at zero
    unfold slope
    linear_combination zero
  dsimp only
  rw [linear lo, linear hi]
  rcases (sub_ne_zero.mpr different).lt_or_gt with neg | pos
  · exact Or.inr ⟨mul_pos_of_neg_of_neg (sub_neg.mpr before) neg,
      mul_neg_of_pos_of_neg (sub_pos.mpr after) neg⟩
  · exact Or.inl ⟨mul_neg_of_neg_of_pos (sub_neg.mpr before) pos,
      mul_pos (sub_pos.mpr after) pos⟩

namespace ClippedOrbitFaceArc

variable {A : PositionedRegularCut v a} {g : G} {i : Bool} {f : CoverCell v 1 3}
variable {n m : ℤ}

private theorem dist_eq_add_of_chart_param (arc : ClippedOrbitFaceArc A g i n f)
    (x : ℍ) {t : unitInterval} (inside : t ∈ Icc arc.lo arc.hi)
    (atX : coordinates x = faceCoordinates f.base (arc.point t).1.val) (r : Bool) :
    dist (arc.idealEndpoint (!r)) (arc.idealEndpoint r) =
      dist (arc.idealEndpoint (!r)) x + dist x (arc.idealEndpoint r) := by
  obtain ⟨h, face, arcEq⟩ := arc.exists_cutGerm
  let p := A.orbitCutPositions g n
  let q := fun e => cutCoordinate v 1 e (p e)
  have chart (s : unitInterval) :
      faceIdealPoint f.base (arc.point s).1.val (arc.point_inTriangle s) = cutGermIdealArc p h s := by
    apply coordinates_injective
    rw [coordinates_faceIdealPoint, coordinates_cutGermIdealArc, face, ← arcEq s]
  have xIs : x = cutGermIdealArc p h t := by
    apply coordinates_injective
    rw [atX, coordinates_cutGermIdealArc, face, ← arcEq t]
  have along : dist (arc.idealEndpoint false) (arc.idealEndpoint true) =
      dist (arc.idealEndpoint false) x + dist x (arc.idealEndpoint true) := by
    change dist (faceIdealPoint f.base (arc.point arc.lo).1.val (arc.point_inTriangle arc.lo))
      (faceIdealPoint f.base (arc.point arc.hi).1.val (arc.point_inTriangle arc.hi)) = _
    simp only [ClippedOrbitFaceArc.idealEndpoint, Bool.false_eq_true, ite_false, ite_true, chart, xIs]
    have add (u w : unitInterval) (order : u ≤ w) :
        chordCoordinate (idealPoint_inTriangle q h) (idealPoint_inTriangle q ((cutNormalType v 1 _).other h)) w -
          chordCoordinate (idealPoint_inTriangle q h) (idealPoint_inTriangle q ((cutNormalType v 1 _).other h)) u =
          dist (cutGermIdealArc p h u) (cutGermIdealArc p h w) :=
      chordCoordinate_sub _ _ u w order
    linarith only [add arc.lo arc.hi arc.ordered.le, add arc.lo t inside.1, add t arc.hi inside.2]
  cases r
  · change dist (arc.idealEndpoint true) (arc.idealEndpoint false) =
      dist (arc.idealEndpoint true) x + dist x (arc.idealEndpoint false)
    rw [dist_comm (arc.idealEndpoint true) (arc.idealEndpoint false), along,
      dist_comm (arc.idealEndpoint false) x, dist_comm x (arc.idealEndpoint true), add_comm]
  · exact along

set_option maxHeartbeats 2500000 in
/-- A located short point on each side gives the same lower bound for
the full corner, with either parametrization of its clipped pieces. -/
theorem cornerSaving_gt_of_located_points
    (left : ClippedOrbitFaceArc A g i n f) (right : ClippedOrbitFaceArc A g i m f)
    (r s : Bool) (x z jointPoint : ℍ) {bound : ℝ}
    (saving : bound < min (dist x jointPoint) (min (dist jointPoint z)
      (dist x jointPoint + dist jointPoint z - dist x z)))
    (jointLeft : coordinates jointPoint = coordinates (left.idealEndpoint r))
    (jointRight : coordinates jointPoint = coordinates (right.idealEndpoint s))
    {u w : unitInterval} (insideLeft : u ∈ Icc left.lo left.hi) (insideRight : w ∈ Icc right.lo right.hi)
    (atLeft : coordinates x = faceCoordinates f.base (left.point u).1.val)
    (atRight : coordinates z = faceCoordinates f.base (right.point w).1.val) :
    bound < left.cornerSaving right r s := by
  have joinL := coordinates_injective jointLeft
  have joinR := coordinates_injective jointRight
  have joint : left.idealEndpoint r = right.idealEndpoint s := joinL.symm.trans joinR
  have onLeft := dist_eq_add_of_chart_param left x insideLeft atLeft r
  have onRight := dist_eq_add_of_chart_param right z insideRight atRight s
  have rightDistance : dist (left.idealEndpoint r) (right.idealEndpoint (!s)) =
      dist (left.idealEndpoint r) z + dist z (right.idealEndpoint (!s)) := by
    rw [joint, dist_comm (right.idealEndpoint s) (right.idealEndpoint (!s)), onRight,
      dist_comm (right.idealEndpoint (!s)) z,
      dist_comm z (right.idealEndpoint s), add_comm]
  rw [joinL] at saving
  exact saving.trans_le (left.cornerSaving_ge_of_subsegments right r s joint
    x z onLeft rightDistance)

set_option maxHeartbeats 2500000 in
/-- Locating the probes on the two clipped pieces makes their entire
first-order saving available in the facewise length comparison. -/
theorem cornerSaving_gt_of_located_probes
    (left : ClippedOrbitFaceArc A g i n f) (right : ClippedOrbitFaceArc A g i m f)
    (r s : Bool) {x x' y y' : ℍ} {leftSide rightSide : Bool} {bound : ℝ}
    (probe : ChordCornerProbes x x' y y' leftSide rightSide bound)
    (jointLeft : coordinates probe.joint = coordinates (left.idealEndpoint r))
    (jointRight : coordinates probe.joint = coordinates (right.idealEndpoint s))
    {u w : unitInterval} (insideLeft : u ∈ Icc left.lo left.hi) (insideRight : w ∈ Icc right.lo right.hi)
    (atLeft : coordinates probe.leftPoint = faceCoordinates f.base (left.point u).1.val)
    (atRight : coordinates probe.rightPoint = faceCoordinates f.base (right.point w).1.val) :
    bound < left.cornerSaving right r s := by
  exact left.cornerSaving_gt_of_located_points right r s probe.leftPoint probe.rightPoint probe.joint
    probe.saving jointLeft jointRight insideLeft insideRight atLeft atRight

end ClippedOrbitFaceArc

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.opposite_cutFaceLevel_at_parameters
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ClippedOrbitFaceArc.cornerSaving_gt_of_located_probes

