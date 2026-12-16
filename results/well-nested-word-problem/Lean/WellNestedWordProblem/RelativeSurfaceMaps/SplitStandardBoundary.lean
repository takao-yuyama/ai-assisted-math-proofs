import WNSurfaceGraphFreePiece

/-! In an orientable standard model, adding a free generator splits
the distinguished boundary into two. All other boundary generators
and handles retain their values. -/

namespace WellNestedWordProblem.SurfaceGraph

open WellNestedWordProblem.SurfaceOrientation

variable {g b : ℕ} {G : Type} [Group G]

private def includeName : Name g b → Name g (b+1)
  | .inl h => .inl h
  | .inr j => .inr j.castSucc

def boundaryInclusion : FreeGroup (Name g b) →* FreeGroup (Name g (b+1)) :=
  FreeGroup.lift (FreeGroup.of ∘ includeName)

def boundaryExtension (f : FreeGroup (Name g b) →* G) (x : G) :
    FreeGroup (Name g (b+1)) →* G :=
  FreeGroup.lift fun
  | .inl h => f (FreeGroup.of (.inl h))
  | .inr j => Fin.lastCases x (fun i => f (FreeGroup.of (.inr i))) j

theorem boundaryExtension_comp (f : FreeGroup (Name g b) →* G) (x : G) :
    (boundaryExtension f x).comp boundaryInclusion = f := by
  apply FreeGroup.ext_hom
  rintro (h|i)
  · simp [boundaryInclusion,includeName,boundaryExtension]
  · simp [boundaryInclusion,includeName,boundaryExtension]

theorem boundaryExtension_generator (f : FreeGroup (Name g b) →* G) (x : G) :
    boundaryExtension f x (FreeGroup.of (.inr (Fin.last b))) = x := by
  simp [boundaryExtension]

theorem ordinary_boundary (g b : ℕ) (i : Fin b) :
    (freeModel g b).generators.boundary i.castSucc = FreeGroup.of (.inr i) := by
  change (freeBasis g b).boundary i.castSucc = _
  simp [freeBasis,leaveOne,rimGen]

private theorem last_boundary (g b : ℕ) :
    (freeModel g b).generators.boundary (Fin.last b) =
      (letters (pairs FreeGroup.of) * edges (rimGen FreeGroup.of))⁻¹ := by
  change (freeBasis g b).boundary (Fin.last b) = _
  change Fin.snoc (α := fun _ => FreeGroup (Name g b)) (rimGen FreeGroup.of)
    ((letters (pairs FreeGroup.of) * edges (rimGen FreeGroup.of))⁻¹) (Fin.last b) = _
  exact Fin.snoc_last ..

theorem boundaryExtension_preserves (f : FreeGroup (Name g b) →* G) (x : G) (i : Fin b) :
    boundaryExtension f x ((freeModel g (b+1)).generators.boundary i.castSucc.castSucc) =
      f ((freeModel g b).generators.boundary i.castSucc) := by
  rw [ordinary_boundary,ordinary_boundary]
  simp [boundaryExtension]

theorem boundaryExtension_first (f : FreeGroup (Name g b) →* G) (x : G) :
    boundaryExtension f x ((freeModel g (b+1)).generators.boundary (Fin.last b).castSucc) = x := by
  rw [ordinary_boundary,boundaryExtension_generator]

/-- The two new boundary values multiply to the original distinguished
boundary value in the standard relation. -/
theorem boundaryExtension_last (f : FreeGroup (Name g b) →* G) (x : G) :
    boundaryExtension f x ((freeModel g (b+1)).generators.boundary (Fin.last (b+1))) =
      x⁻¹ * f ((freeModel g b).generators.boundary (Fin.last b)) := by
  let e := boundaryExtension f x
  have handles :
      (pairMap e ∘ pairs FreeGroup.of : Handles g G) = (pairMap f ∘ pairs FreeGroup.of) := by
    funext i
    change (e (FreeGroup.of (.inl (.inl i))),e (FreeGroup.of (.inl (.inr i)))) = _
    simp [e,boundaryExtension,pairs,pairMap]
  have other : (e ∘ rimGen FreeGroup.of : Boundaries (b+1) G) =
      Fin.snoc (f ∘ rimGen FreeGroup.of) x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact boundaryExtension_generator f x
    · rw [Fin.snoc_castSucc]
      simp [e,boundaryExtension,rimGen]
  change e ((freeModel g (b+1)).generators.boundary (Fin.last (b+1))) = _
  rw [last_boundary,last_boundary,map_inv,map_mul,map_letters,handles,map_edges,other,edges_snoc,
    map_inv,map_mul,map_letters,map_edges]
  group

end WellNestedWordProblem.SurfaceGraph

#print axioms WellNestedWordProblem.SurfaceGraph.boundaryExtension_comp
#print axioms WellNestedWordProblem.SurfaceGraph.boundaryExtension_last
