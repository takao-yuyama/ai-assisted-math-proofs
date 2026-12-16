import WNGeometryRayTopology
import Mathlib.Tactic

namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.SequenceBoundary
variable {X:Type} {D:Distance X}

/-- Logarithmic loss of Gromov product along an edge chain. No path
or vertex of a Cayley graph is assumed in this estimate. -/
theorem deep_chain (C:Nat) (hyp:Rips.FourPoint D C) (o:X) (n:Nat) (p:Nat→X) (N k:Nat)
    (positive:0<N) (short:N≤2^n) (edges:∀j<N,Deep D o (k+n*C) (p j) (p (j+1))) :
    Deep D o k (p 0) (p N) := by
  induction n generalizing p N k with
  | zero =>
    have hn:N=1 := by simpa using le_antisymm short positive
    simpa [hn] using edges 0 positive
  | succ n ih =>
    let mid := 2^n
    have cap : N≤mid+mid := by simpa [mid,pow_succ,Nat.mul_two] using short
    have fit : k+(n+1)*C=(k+C)+n*C := by ring
    rw [fit] at edges
    by_cases half:N≤mid
    · have e := ih p N (k+C) positive half edges
      unfold Deep at e ⊢; omega
    · have len : 0<N-mid := by omega
      have e := ih p mid (k+C) (by dsimp [mid]; positivity) le_rfl (fun j hj=>edges j (by omega))
      have f := ih (fun j=>p (mid+j)) (N-mid) (k+C) len (by omega)
        (fun j hj=>by simpa only [Nat.add_assoc] using edges (mid+j) (by omega))
      rw [Nat.add_zero,show mid+(N-mid)=N by omega] at f
      exact deep_comp C hyp o _ _ _ k e f

private theorem exp_quad {n:Nat} (h:4≤n) : n*n≤2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith only [ih,hn]

/-- For a detour of length at most P(d+1), one can take a logarithmic
number of halvings while spending less than the available depth d. -/
theorem budget_for_detour (C L P:Nat) :
    ∃M:Nat,∀d:Nat,M≤d → ∃n:Nat,P*(d+1) ≤ 2^n ∧ L+(2*C+1+n*C) ≤ d := by
  let A := L+3*C+2
  let B := 4+2*(P*A)
  refine ⟨A*(B+1),?_⟩
  intro d hd
  have pos : 0<A := by dsimp [A]; omega
  let n := d/A
  have big : B+1≤n := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using hd)
  have h1 : n*A≤d := Nat.div_mul_le_self d A
  have h2 : d+1 ≤ (n+1)*A := by
    have rem := Nat.mod_lt d pos
    have val := Nat.mod_add_div d A
    rw [Nat.mul_comm A _] at val
    dsimp only [n]; rw [Nat.add_mul]; omega
  have room : L+(2*C+1+n*C)≤d := by
    have npos : 1≤n := by omega
    have prod := Nat.mul_le_mul_right (L+2*C+2) npos
    dsimp [A] at h1
    nlinarith only [prod,h1]
  refine ⟨n,?_,room⟩
  have bnd : 2*(P*A) ≤ n := by dsimp [B] at big; omega
  have nz : 1≤n := by omega
  calc P*(d+1) ≤ P*((n+1)*A) := Nat.mul_le_mul_left P h2
       _ ≤ n*n := by nlinarith only [Nat.mul_le_mul_left n bnd,Nat.mul_le_mul_left (P*A) nz]
       _ ≤ 2^n := exp_quad (by dsimp [B] at big; omega)

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.deep_chain
#print axioms WellNestedWordProblem.Geometry.RayBoundary.budget_for_detour
