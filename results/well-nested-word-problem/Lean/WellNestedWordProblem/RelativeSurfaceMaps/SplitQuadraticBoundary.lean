import WellNestedWordProblem.RelativeSurfaceMaps.SplitBoundaryRetraction

/-! Reverse the contraction of a dual edge between two boundary rows.
The new boundary values are inverse-conjugate to the two original rows,
and the map into the ambient free group remains a split embedding. -/

namespace WellNestedWordProblem.SurfaceGraph.Polygon

variable {X : Type} {g b : ℕ}

private theorem inclusion_reads (a : X) (w : Word X) (away : ¬ uses w a) :
    otherInclusion a (value FreeGroup.of (trim a w)) = value FreeGroup.of w := by
  rw [← val_map]
  have eq : otherInclusion a ∘ FreeGroup.of = FreeGroup.of ∘ Subtype.val := by
    funext i
    exact FreeGroup.lift_apply_of
  rw [eq]
  exact trim_value FreeGroup.of a w away

variable [DecidableEq X]

/-- Lift a model of the contracted row to a model that reads both
original rows, with the old marked generators preserved. -/
theorem split_quadratic_boundary (a : Lit X) (u v : Word X) (away : ¬ uses (u ++ v) a.1)
    (f : FreeGroup (Name g b) →* FreeGroup (Other a.1))
    (r : FreeGroup (Other a.1) →* FreeGroup (Name g b))
    (back : r.comp f = MonoidHom.id _) (k : FreeGroup (Other a.1))
    (merged : f ((freeModel g b).generators.boundary (Fin.last b)) =
      k * (value FreeGroup.of (trim a.1 (u ++ v)))⁻¹ * k⁻¹) :
    ∃ e : FreeGroup (Name g (b+1)) →* FreeGroup X,
      (∃ ρ : FreeGroup X →* FreeGroup (Name g (b+1)), ρ.comp e = MonoidHom.id _) ∧
      (∀ i : Fin b, e ((freeModel g (b+1)).generators.boundary i.castSucc.castSucc) =
        otherInclusion a.1 (f ((freeModel g b).generators.boundary i.castSucc))) ∧
      (∃ s : FreeGroup X, e ((freeModel g (b+1)).generators.boundary (Fin.last b).castSucc) =
        s * (value FreeGroup.of (flip a :: v))⁻¹ * s⁻¹) ∧
      ∃ t : FreeGroup X, e ((freeModel g (b+1)).generators.boundary (Fin.last (b+1))) =
        t * (value FreeGroup.of (a :: u))⁻¹ * t⁻¹ := by
  let inc := otherInclusion a.1
  let s := k * (value FreeGroup.of (trim a.1 v))⁻¹
  let t := k⁻¹
  let x := inc s * signed a.2 (FreeGroup.of a.1) * inc t
  let e := boundaryExtension (inc.comp f) x
  have pair : ¬ uses u a.1 ∧ ¬ uses v a.1 := by simpa only [uses_append,not_or] using away
  have next : x = inc k * (value FreeGroup.of v)⁻¹ * lit FreeGroup.of a * (inc k)⁻¹ := by
    unfold x s t lit
    rw [map_mul,map_inv,map_inv,inclusion_reads _ _ pair.2]
  let z := (inc k) * (lit FreeGroup.of a)⁻¹
  refine ⟨e,split_boundary_retraction f r back s t a.2,?_,⟨inc k,?_⟩,⟨z,?_⟩⟩
  · intro i
    exact boundaryExtension_preserves (inc.comp f) x i
  · dsimp only [e]
    rw [boundaryExtension_first,next,val_cons,lit_flip,mul_inv_rev,inv_inv]
    group
  · dsimp only [e]
    rw [boundaryExtension_last,next]
    have merged_value : (inc.comp f) ((freeModel g b).generators.boundary (Fin.last b)) =
      inc k * (value FreeGroup.of u * value FreeGroup.of v)⁻¹ * (inc k)⁻¹ := by
      change inc (f ((freeModel g b).generators.boundary (Fin.last b))) = _
      rw [merged,map_mul,map_mul,map_inv,map_inv,inclusion_reads _ _ away,val_append]
    rw [merged_value,val_cons]
    dsimp [z]
    group

end WellNestedWordProblem.SurfaceGraph.Polygon

#print axioms WellNestedWordProblem.SurfaceGraph.Polygon.split_quadratic_boundary
