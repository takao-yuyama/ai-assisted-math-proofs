import WNGeometryAlternatingQuasiconvex

/-! Uniform tracking for a chain with long interior links.
The two outer links are handled by geodesic triangles. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {V : Type} {D : Distance V}

theorem near_with_long_interiors (geo : Geodesic D) (C K R : ℕ) (hyp : Rips.FourPoint D C)
    (S : Set V) (p : ℕ → V) (n : ℕ) (atLeastTwo : 2 ≤ n)
    (turns : Corners D p (fun _ => K) n)
    (long : ∀ i, 0 < i → i+1 < n → K+2*C < D.d (p i) (p (i+1)))
    (links : ∀ i<n, ArcNear D S (p i) (p (i+1)) R) :
    ArcNear D S (p 0) (p n) (R+3*(K+3*C)+5*C) := by
  let cap := R+3*(K+3*C)+C
  have small : R≤cap := by dsimp [cap]; omega
  by_cases short : n=2
  · subst n
    exact arc_mono (join_near geo C hyp S (p 0) (p 1) (p 2) R (links 0 (by omega)) (links 1 (by omega)))
      (by omega)
  let q (i : ℕ) := p (i+1)
  let l := n-2
  have positive : 0 < l := by dsimp [l]; omega
  have corner : Corners D q (fun _ => K) l := by
    intro i hi
    simpa only [q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using turns (i+1) (by dsimp [l] at hi; omega)
  have gap : Gaps D C q (fun _ => K) l := by
    intro i hi
    have wide := long (i+1) (by omega) (by dsimp [l] at hi; omega)
    change K+K+3*C < 2*D.d (p (i+1)) (p (i+1+1))
    omega
  have window (i : ℕ) (hi : i≤l) :
      D.d (q 0) (q i)+D.d (q i) (q l) ≤ D.d (q 0) (q l)+(K+2*C) := by
    cases i with
    | zero => rw [D.refl]; omega
    | succ i =>
      have e := interior_excess C hyp q (fun _ => K) l corner gap i (by omega)
      change D.d (q 0) (q (i+1))+D.d (q (i+1)) (q l) ≤ D.d (q 0) (q l)+K+2*C at e
      simpa only [Nat.add_assoc] using e
  have core := chain_near geo C hyp S q l (K+2*C) R positive window
    (fun i hi => links (i+1) (by dsimp [l] at hi; omega))
  have endAt : l+1=n-1 := by dsimp [l]; omega
  change ArcNear D S (p 1) (p (l+1)) (R+3*(K+2*C+C)+C) at core
  rw [endAt] at core
  have capCore : ArcNear D S (p 1) (p (n-1)) cap := arc_mono core (by dsimp [cap]; omega)
  have first := join_near geo C hyp S (p 0) (p 1) (p (n-1)) cap
    (arc_mono (links 0 (by omega)) small) capCore
  have last := links (n-1) (by omega)
  rw [show n-1+1=n by omega] at last
  exact arc_mono (join_near geo C hyp S (p 0) (p (n-1)) (p n) (cap+2*C) first
    (arc_mono last (by omega))) (by dsimp [cap]; omega)

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.near_with_long_interiors
