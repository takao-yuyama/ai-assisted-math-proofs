import WellNestedWordProblem.RelativeSurfaceMaps.SplitQuadraticBoundary
import WellNestedWordProblem.RelativeSurfaceMaps.OpenBoundaryOrder
import WNSurfaceGraphCoveredPeripherals

/-! The two-row step can start at any boundary of a standard model.
The unchanged boundaries keep their representatives in order. -/

namespace WellNestedWordProblem.SurfaceGraph.Polygon

open WellNestedWordProblem.SurfaceGraph.OpenSurface

variable {X : Type} [DecidableEq X] {g b : ℕ}

/-- Split an arbitrary marked boundary into the two inverse-conjugate
rows associated with an opposed pair of letters. -/
theorem split_quadratic_at (a : Lit X) (u v : Word X) (away : ¬ uses (u ++ v) a.1)
    (f : FreeGroup (Name g b) →* FreeGroup (Other a.1))
    (r : FreeGroup (Other a.1) →* FreeGroup (Name g b))
    (back : r.comp f = MonoidHom.id _) (atBoundary : Fin (b+1)) (k : FreeGroup (Other a.1))
    (merged : f ((freeModel g b).generators.boundary atBoundary) =
      k * (value FreeGroup.of (trim a.1 (u ++ v)))⁻¹ * k⁻¹) :
    ∃ e : FreeGroup (Name g (b+1)) →* FreeGroup X,
      (∃ ρ : FreeGroup X →* FreeGroup (Name g (b+1)), ρ.comp e = MonoidHom.id _) ∧
      (∀ i : Fin b, e ((freeModel g (b+1)).generators.boundary i.castSucc.castSucc) =
        otherInclusion a.1 (f ((freeModel g b).generators.boundary (atBoundary.succAbove i)))) ∧
      (∃ s : FreeGroup X, e ((freeModel g (b+1)).generators.boundary (Fin.last b).castSucc) =
        s * (value FreeGroup.of (flip a :: v))⁻¹ * s⁻¹) ∧
      ∃ t : FreeGroup X, e ((freeModel g (b+1)).generators.boundary (Fin.last (b+1))) =
        t * (value FreeGroup.of (a :: u))⁻¹ * t⁻¹ := by
  let old := freeModel g b
  obtain ⟨P⟩ := mark_last old atBoundary
  let q := old.compare P.model
  let F := f.comp q.toMonoidHom
  let R := q.symm.toMonoidHom.comp r
  have retraction : R.comp F = MonoidHom.id _ := by
    ext x
    change q.symm (r (f (q (FreeGroup.of x)))) = FreeGroup.of x
    rw [show r (f (q (FreeGroup.of x))) = q (FreeGroup.of x) from
      DFunLike.congr_fun back _,q.symm_apply_apply]
  have change_last : F (old.generators.boundary (Fin.last b)) =
      (f P.turn * k) * (value FreeGroup.of (trim a.1 (u ++ v)))⁻¹ * (f P.turn * k)⁻¹ := by
    change f (q (old.generators.boundary (Fin.last b))) = _
    rw [WellNestedWordProblem.SurfaceGraph.Rim.compare_boundary,P.end_value,map_mul,map_mul,map_inv,merged]
    group
  obtain ⟨e,ρ,ordinary,first,newLast⟩ :=
    split_quadratic_boundary a u v away F R retraction (f P.turn * k) change_last
  refine ⟨e,ρ,?_,first,newLast⟩
  intro i
  rw [ordinary]
  congr 1
  change f (q (old.generators.boundary i.castSucc)) = _
  rw [WellNestedWordProblem.SurfaceGraph.Rim.compare_boundary,P.remaining]

end WellNestedWordProblem.SurfaceGraph.Polygon

#print axioms WellNestedWordProblem.SurfaceGraph.Polygon.split_quadratic_at
