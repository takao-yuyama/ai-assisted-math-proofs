import WNGeometryBoundaryEnds

namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary MullerSchupp.GroupComparisons
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

/-- The discrete equal-radius detour condition of Bestvina--Mess, with
a fixed loss A in the radius and a uniform length for each gap M. -/
def AnnularPaths {X:Type} (D:Distance X) (o:X) (A:Nat) :=
  ∀M:Nat,∃L:Nat,∀x y:X,∀R:Nat,D.d o x=R → D.d o y=R → D.d x y≤M →
    ∃(w:Nat→X) (n:Nat),w 0=x ∧ w n=y ∧ n≤L ∧
      (∀j≤n,R≤D.d o (w j)+A) ∧ ∀j<n,D.d (w j) (w (j+1))≤1

theorem staggered_checkpoint {X:Type} {D:Distance X} {o:X} (r s:Ray D o) (t u k:Nat)
    (room:2*k + D.d (r.pt t) (s.pt u) ≤ t+u) : EventuallyBoth (Deep D o k) r.pt s.pt := by
  refine ⟨max t u,?_⟩
  intro i j hi hj
  have ti := (Nat.le_max_left t u).trans hi
  have uj := (Nat.le_max_right t u).trans hj
  have l := D.triangle (r.pt i) (r.pt t) (s.pt u)
  have h := D.triangle (r.pt i) (s.pt u) (s.pt j)
  rw [D.symm (r.pt i) (r.pt t),r.iso t i ti] at l
  rw [s.iso u j uj] at h
  unfold Deep; rw [r.rad,s.rad]; omega

/-- At refinement level n, adjacent members become close at any prescribed
larger level n+gain. Every intermediate ray stays uniformly near the
first endpoint in the boundary topology. -/
def RefineChains {X:Type} (D:Distance X) (o:X) (gain B:Nat) :=
  ∀n:Nat,∀p q:Boundary D o,Close p q (n+B) →
    ∃(w:Nat→Boundary D o) (k:Nat),w 0=p ∧ w k=q ∧
      (∀j≤k,Close p (w j) n) ∧ ∀j<k,Close (w j) (w (j+1)) (n+B+gain)

variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem refined_from_detours (m:Marking ev) (C A gain:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (ann:AnnularPaths (wordDistance m) 1 A) :
    ∃B:Nat,RefineChains (wordDistance m) 1 gain B := by
  classical
  let O := wordDistance m
  choose vis shadows using visual m C hyp unb
  let jump := A+8*C+gain+2
  obtain ⟨L,detour⟩ := ann (2*jump+2*C)
  let B := L+4*C+A+1
  refine ⟨B,?_⟩
  intro n p q near
  let a := repr p; let b := repr q
  let R := n+B+jump
  have fwd : n+B≤R := Nat.le_add_right .. 
  have init := synchronized C hyp a b (n+B) near
  have d0 := a.iso (n+B) R fwd
  have d1 := b.iso (n+B) R fwd
  have short : O.d (a.pt R) (b.pt R)≤2*jump+2*C := by
    have l := O.triangle (a.pt R) (a.pt (n+B)) (b.pt (n+B))
    have r := O.triangle (a.pt R) (b.pt (n+B)) (b.pt R)
    rw [O.symm (a.pt R) (a.pt (n+B))] at l
    change O.d (a.pt (n+B)) (a.pt R) = R-(n+B) at d0
    change O.d (b.pt (n+B)) (b.pt R) = R-(n+B) at d1
    change O.d _ _≤2*C at init
    have sub : R-(n+B)=jump := by dsimp [R]; omega
    rw [sub] at d0 d1; omega
  obtain ⟨path,k,w0,wk,len,out,step⟩ := detour _ _ R (a.rad R) (b.rad R) short
  let rad (j:Nat) := O.d 1 (path j)
  let v (j:Nat) := vis (path j)
  have approx (j:Nat) : O.d (path j) ((repr (v j)).pt (rad j))≤4*C := shadows _
  have far (j) (hj:j≤k) : R≤rad j + A := out j hj
  have walked (j) (hj:j≤k) : O.d (path 0) (path j)≤j := by
    induction j with
    | zero => exact (O.refl _).le
    | succ j ih =>
      have s := step j (by omega)
      change O.d _ _≤1 at s
      exact (O.triangle _ (path j) _).trans (Nat.add_le_add (ih (by omega)) s)
  have pointNear (j) (hj:j≤k) : Close p (v j) n := by
    apply staggered_checkpoint a _ R (rad j)
    have d := walked j hj; rw [w0] at d
    have t := O.triangle (a.pt R) (path j) ((repr (v j)).pt (rad j))
    have u := approx j; have r := far j hj
    change 2*n+O.d _ _≤R+rad j
    dsimp [R,B] at *; omega
  have adjacent (j) (hj:j<k) : Close (v j) (v (j+1)) (n+B+gain) := by
    apply staggered_checkpoint _ _ (rad j) (rad (j+1))
    have s := step j hj
    change O.d _ _≤1 at s
    have l := O.triangle ((repr (v j)).pt (rad j)) (path j) (path (j+1))
    have r := O.triangle ((repr (v j)).pt (rad j)) (path (j+1)) ((repr (v (j+1))).pt (rad (j+1)))
    rw [O.symm _ (path j)] at l
    have u := approx j; have v' := approx (j+1)
    have f := far j hj.le; have f' := far (j+1) hj
    change 2*(n+B+gain)+O.d _ _≤rad j+rad (j+1)
    dsimp [R,jump] at f f'; omega
  have start : Close p (v 0) (n+B+gain) := by
    apply staggered_checkpoint a _ R (rad 0)
    have u := approx 0; rw [w0] at u
    have f := far 0 (Nat.zero_le _)
    change 2*(n+B+gain)+O.d _ _≤R+rad 0
    dsimp [R,jump] at *; omega
  have finish : Close (v k) q (n+B+gain) := by
    apply staggered_checkpoint _ b (rad k) R
    have u := approx k; rw [wk] at u
    have f := far k le_rfl
    change 2*(n+B+gain)+O.d _ _≤rad k+R
    rw [O.symm _ (b.pt R)]; dsimp [R,jump] at *; omega
  let w (i:Nat) := if i=0 then p else if k+2 ≤ i then q else v (i-1)
  refine ⟨w,k+2,by simp [w],by simp [w],?_,?_⟩
  · intro j hj
    unfold w
    split
    · exact close_self p n
    split
    · exact both_mono (Nat.le_add_right ..) near
    · exact pointNear _ (by omega)
  · intro j hj
    by_cases zero:j=0
    · subst j; simpa [w] using start
    by_cases last:j=k+1
    · subst j; simpa [w] using finish
    have jj : j-1<k := by omega
    have id : j-1+1=j := by omega
    simpa [w,zero,show ¬k+2 ≤ j by omega,show ¬k+2 ≤ j+1 by omega,id] using adjacent (j-1) jj

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.refined_from_detours
