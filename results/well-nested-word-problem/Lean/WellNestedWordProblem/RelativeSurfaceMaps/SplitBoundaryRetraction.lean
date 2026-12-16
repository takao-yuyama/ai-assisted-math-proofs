import WellNestedWordProblem.RelativeSurfaceMaps.SplitStandardBoundary
import WNSurfaceGraphMultiTrim

/-! Splitting a boundary across a paired letter keeps the embedded
surface group a retract of the ambient free group. -/

namespace WellNestedWordProblem.SurfaceGraph.Polygon

open WellNestedWordProblem.SurfaceOrientation

variable {X : Type} [DecidableEq X] {g b : ℕ} (a : X)

def otherInclusion : FreeGroup (Other a) →* FreeGroup X :=
  FreeGroup.lift (FreeGroup.of ∘ Subtype.val)

variable {a}
variable (f : FreeGroup (Name g b) →* FreeGroup (Other a))
variable (r : FreeGroup (Other a) →* FreeGroup (Name g b))
variable (back : r.comp f = MonoidHom.id _)

include back in
theorem split_boundary_retraction (s t : FreeGroup (Other a)) (orientation : Bool) :
    let inc := otherInclusion a
    let x := inc s * signed orientation (FreeGroup.of a) * inc t
    let e := boundaryExtension (inc.comp f) x
    ∃ ρ : FreeGroup X →* FreeGroup (Name g (b+1)), ρ.comp e = MonoidHom.id _ := by
  classical
  let inc := otherInclusion a
  let x := inc s * signed orientation (FreeGroup.of a) * inc t
  let e := boundaryExtension (inc.comp f) x
  let u : FreeGroup (Name g (b+1)) := FreeGroup.of (.inr (Fin.last b))
  let c : FreeGroup (Name g b) →* FreeGroup (Name g (b+1)) := boundaryInclusion
  let rot := (c (r s))⁻¹ * u * (c (r t))⁻¹
  let assign (v : X) : FreeGroup (Name g (b+1)) :=
    if h : v = a then signed orientation rot else c (r (FreeGroup.of ⟨v,h⟩))
  let ρ := FreeGroup.lift assign
  have comp : ρ.comp inc = c.comp r := by
    apply FreeGroup.ext_hom
    intro v
    change ρ (FreeGroup.lift (FreeGroup.of ∘ Subtype.val) (FreeGroup.of v)) =
      c (r (FreeGroup.of v))
    rw [FreeGroup.lift_apply_of]
    change FreeGroup.lift assign (FreeGroup.of v.val) = _
    rw [FreeGroup.lift_apply_of]
    simp only [assign,dite_eq_right v.property]
  have old (v : FreeGroup (Name g b)) : ρ (e (c v)) = c v := by
    have incl := DFunLike.congr_fun (boundaryExtension_comp (inc.comp f) x) v
    change e (c v) = inc (f v) at incl
    rw [incl]
    have read : ρ (inc (f v)) = c (r (f v)) := DFunLike.congr_fun comp (f v)
    rw [read]
    exact congrArg c (DFunLike.congr_fun back v)
  have x_ρ : ρ x = u := by
    have read (v : FreeGroup (Other a)) : ρ (inc v) = c (r v) := DFunLike.congr_fun comp v
    have a_ρ : ρ (signed orientation (FreeGroup.of a)) = rot := by
      rw [← signed_map]
      change signed orientation (FreeGroup.lift assign (FreeGroup.of a)) = rot
      rw [FreeGroup.lift_apply_of]
      simp only [assign,dite_eq_left rfl,signed_twice]
    change ρ (inc s * signed orientation (FreeGroup.of a) * inc t) = u
    rw [map_mul,map_mul,read,read,a_ρ]
    dsimp [rot]
    group
  refine ⟨ρ,?_⟩
  apply FreeGroup.ext_hom
  rintro (handle|port)
  · have key : c (FreeGroup.of (.inl handle)) = FreeGroup.of (.inl handle) := by
      unfold c boundaryInclusion
      rw [FreeGroup.lift_apply_of]
      rfl
    change ρ (e (FreeGroup.of (.inl handle))) = FreeGroup.of (.inl handle)
    simpa only [key] using old (FreeGroup.of (.inl handle))
  · refine Fin.lastCases ?_ (fun j => ?_) port
    · change ρ (e u) = u
      rw [show e u = x from boundaryExtension_generator (inc.comp f) x,x_ρ]
    · have key : c (FreeGroup.of (.inr j)) = FreeGroup.of (.inr j.castSucc) := by
        unfold c boundaryInclusion
        rw [FreeGroup.lift_apply_of]
        rfl
      change ρ (e (FreeGroup.of (.inr j.castSucc))) = FreeGroup.of (.inr j.castSucc)
      simpa only [key] using old (FreeGroup.of (.inr j))

end WellNestedWordProblem.SurfaceGraph.Polygon

#print axioms WellNestedWordProblem.SurfaceGraph.Polygon.split_boundary_retraction
