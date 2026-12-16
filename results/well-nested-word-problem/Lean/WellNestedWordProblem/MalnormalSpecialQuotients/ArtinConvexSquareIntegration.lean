import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexLocal
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricMedians
import WellNestedWordProblem.CubicalGeometry.SquarePaths

/-! The convex developed carriers have the quadrangle condition.
As a result square-compatible edge values admit an endpoint potential. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {L : Type} {E : L → L → Prop}

private theorem distance_swap (x y : Artin E) : dist E x y = dist E y x :=
  (wordMetric E).symm _ _

private theorem between_towards {x z o : Artin E} (edge : Step E x z)
    (near : dist E z o + 1 = dist E x o) : interval E x z o := by
  change dist E x z + dist E z o = dist E x o
  rw [step_one E edge,Nat.add_comm]
  exact near

/-- Grading a convex set by distance to any of its points gives
the descending squares used by the integration theorem. -/
def convexGrading (S : Set (Artin E)) (convex : Convex S) (root : S) : Graded S where
  edge x y := Step E x.val y.val
  symm := step_symm E
  level x := dist E root.val x.val
  layers := by
    intro x y near
    rw [distance_swap root.val x.val,distance_swap root.val y.val]
    exact neighbor_levels E root.val x.val y.val near
  down := by
    intro y nonzero
    have diff : y.val ≠ root.val := fun h => nonzero (by
      rw [h]
      exact (wordMetric E).refl _)
    obtain ⟨z,step,after⟩ := towards E y.val root.val diff
    have inside : z ∈ S := convex _ y.property _ root.property _ (between_towards step after)
    refine ⟨⟨z,inside⟩,step_symm E step,?_⟩
    change dist E root.val z + 1 = dist E root.val y.val
    rwa [distance_swap root.val z,distance_swap root.val y.val]
  diamond := by
    intro y x z xy zy first last distinct
    have hx : dist E x.val root.val + 1 = dist E y.val root.val := by
      rw [distance_swap x.val root.val,distance_swap y.val root.val]
      exact first
    have hz : dist E z.val root.val + 1 = dist E y.val root.val := by
      rw [distance_swap z.val root.val,distance_swap y.val root.val]
      exact last
    obtain ⟨m,xm,zm,near⟩ := lower_corner E root.val y.val x.val z.val
      (step_symm E xy) (step_symm E zy) (fun eq => distinct (Subtype.ext eq)) hx hz
    have inside : m ∈ S := convex _ x.property _ root.property _ (between_towards xm near)
    refine ⟨⟨m,inside⟩,step_symm E xm,step_symm E zm,?_⟩
    change dist E root.val m + 1 = dist E root.val x.val
    rwa [distance_swap root.val m,distance_swap root.val x.val]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull.convexGrading
