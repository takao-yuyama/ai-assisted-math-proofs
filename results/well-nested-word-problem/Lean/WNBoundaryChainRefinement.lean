import WNBoundaryAnnularPaths

namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary Relation
variable {X:Type} {D:Distance X} {o:X}

def AnchoredStep (p:Boundary D o) (n level:Nat) (x y:Boundary D o) :=
  Close x y level ∧ Close p x n ∧ Close p y n

private theorem transport_chain {Z:Type} {r s:Z→Z→Prop} (inc:∀x y,r x y→s x y)
    {x y:Z} (chain:ReflTransGen r x y) : ReflTransGen s x y := by
  induction chain with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (inc _ _ h)

/-- Arbitrarily fine chains can be chosen inside one and the same cone.
In the induction the depth gain compensates for each application of the
four-point inequality. -/
theorem iterate_refinement (C B gain:Nat) (hyp:Rips.FourPoint D C) (gc:C≤gain)
    (refine_:RefineChains D o gain B) (n t:Nat) (p q:Boundary D o) (near:Close p q (n+C+B)) :
    ReflTransGen (AnchoredStep p n (n+C+B+t*gain)) p q := by
  induction t generalizing n p q with
  | zero => exact .single ⟨by simpa using near,close_self _ _,both_mono (by omega) near⟩
  | succ t ih =>
    obtain ⟨w,k,w0,wk,inside,adj⟩ := refine_ (n+C) p q near
    have chain (j:Nat) (hj:j≤k) : ReflTransGen (AnchoredStep p n (n+C+B+(t+1)*gain)) (w 0) (w j) := by
      induction j with
      | zero => exact .refl
      | succ j ind =>
        have chunk := ih (n+gain) (w j) (w (j+1)) (by
          have e := adj j (by omega); convert e using 1 <;> omega)
        apply (ind (by omega)).trans
        apply transport_chain _ chunk
        rintro x y ⟨link,cx,cy⟩
        have first := inside j (by omega)
        have cx' : Close (w j) x (n+C) := both_mono (by omega) cx
        have cy' : Close (w j) y (n+C) := both_mono (by omega) cy
        refine ⟨?_,both_comp C hyp o n first cx',both_comp C hyp o n first cy'⟩
        exact both_mono (by rw [Nat.add_mul,Nat.one_mul]; omega) link
    simpa only [w0,wk] using chain k le_rfl

theorem all_meshes (C B:Nat) (hyp:Rips.FourPoint D C)
    (refine_:RefineChains D o (C+1) B) (n k:Nat) (p q:Boundary D o) (near:Close p q (n+C+B)) :
    ReflTransGen (AnchoredStep p n k) p q := by
  apply transport_chain _ (iterate_refinement C B (C+1) hyp (Nat.le_succ _) refine_ n k p q near)
  rintro x y ⟨h,hx,hy⟩
  exact ⟨both_mono (by rw [Nat.mul_add,Nat.mul_one]; omega) h,hx,hy⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.all_meshes
