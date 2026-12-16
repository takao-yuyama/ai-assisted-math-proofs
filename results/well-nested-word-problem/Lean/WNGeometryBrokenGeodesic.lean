import WNGeometryRips
import Mathlib.Data.Nat.Basic

/-! Four-point local-to-global estimates for broken geodesics with
different cancellation budgets at consecutive corners. This distinction
allows short factors in alternating normal forms. -/
namespace WellNestedWordProblem.Geometry.BrokenGeodesic
variable {V : Type} {D : Distance V}

def Corners (D : Distance V) (p : Nat→V) (budget : Nat→Nat) (n : Nat) :=
  ∀ i, i+2≤n → D.d (p i) (p (i+1)) + D.d (p (i+1)) (p (i+2)) ≤ D.d (p i) (p (i+2))+budget (i+1)

def Gaps (D : Distance V) (C : Nat) (p : Nat→V) (budget : Nat→Nat) (n : Nat) :=
  ∀ i, i<n → budget i+budget (i+1)+3*C<2*D.d (p i) (p (i+1))

/-- The loss when appending the next link only depends on its preceding corner. -/
theorem prefix_bound (C : Nat) (hyp : Rips.FourPoint D C) (p : Nat→V) (b : Nat→Nat) (n : Nat)
    (turns : Corners D p b n) (long : Gaps D C p b n) (i : Nat) (hi : i<n) :
    D.d (p 0) (p i) + D.d (p i) (p (i+1)) ≤ D.d (p 0) (p (i+1)) + b i+C := by
  induction i with
  | zero => rw [D.refl]; omega
  | succ i ih =>
    have prev := ih (by omega)
    have next := turns i (by omega)
    have width := long i (by omega)
    have four := hyp (p 0) (p (i+1)) (p i) (p (i+2))
    change D.d (p 0) (p (i+1)) + D.d (p (i+1)) (p (i+2)) ≤ D.d (p 0) (p (i+2))+b (i+1)+C
    omega

private theorem suffix (C : Nat) (hyp : Rips.FourPoint D C) (p : Nat→V) (b : Nat→Nat) (n : Nat)
    (turns : Corners D p b n) (long : Gaps D C p b n) (i : Nat) (hi : i<n) :
    D.d (p n) (p (i+1)) + D.d (p i) (p (i+1)) ≤ D.d (p n) (p i) + b (i+1)+C := by
  let rev (i:Nat) := p (n-i)
  let rb (i:Nat) := b (n-i)
  have tr : Corners D rev rb n := by
    intro j hj
    dsimp [rev,rb]
    let k := n-(j+2)
    have e : n-j=k+2 := by dsimp [k]; omega
    have f : n-(j+1)=k+1 := by dsimp [k]; omega
    rw [e,f]
    change D.d (p (k+2)) (p (k+1))+D.d (p (k+1)) (p k)≤D.d (p (k+2)) (p k)+b (k+1)
    rw [D.symm (p (k+2)) (p (k+1)),D.symm (p (k+1)) (p k),D.symm (p (k+2)) (p k),Nat.add_comm]
    exact turns k (by omega)
  have gp : Gaps D C rev rb n := by
    intro j hj
    dsimp [rev,rb]
    let k := n-(j+1)
    have e : n-j=k+1 := by dsimp [k]; omega
    rw [e]
    change b (k+1)+b k+3*C<2*D.d (p (k+1)) (p k)
    rw [D.symm,Nat.add_comm (b (k+1)) (b k)]
    exact long k (by dsimp [k]; omega)
  let j := n-(i+1)
  have v := prefix_bound C hyp rev rb n tr gp j (by dsimp [j]; omega)
  dsimp [rev,rb] at v
  rw [show n-j=i+1 by dsimp [j]; omega,
    show n-(j+1)=i by dsimp [j]; omega,D.symm (p (i+1)) (p i)] at v
  exact v

/-- The loss when prepending a link is the suffix form of the same estimate. -/
theorem suffix_bound (C : Nat) (hyp : Rips.FourPoint D C) (p : Nat→V) (b : Nat→Nat) (n : Nat)
    (turns : Corners D p b n) (long : Gaps D C p b n) (i : Nat) (hi : i<n) :
    D.d (p n) (p (i+1)) + D.d (p i) (p (i+1)) ≤ D.d (p n) (p i) + b (i+1)+C :=
  suffix C hyp p b n turns long i hi

/-- Every intermediate vertex has bounded excess with respect to the
two ends, irrespective of the number and lengths of the other links. -/
theorem interior_excess (C : Nat) (hyp : Rips.FourPoint D C) (p : Nat→V) (b : Nat→Nat) (n : Nat)
    (turns : Corners D p b n) (long : Gaps D C p b n) (i : Nat) (hi : i<n) :
    D.d (p 0) (p (i+1))+D.d (p (i+1)) (p n) ≤ D.d (p 0) (p n)+b (i+1)+2*C := by
  have l := prefix_bound C hyp p b n turns long i hi
  have r := suffix C hyp p b n turns long i hi
  have width := long i hi
  have four := hyp (p 0) (p (i+1)) (p i) (p n)
  rw [D.symm (p n) (p (i+1)),D.symm (p n) (p i)] at r
  omega

#print axioms prefix_bound
#print axioms interior_excess
end WellNestedWordProblem.Geometry.BrokenGeodesic
