import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCollarPaths

/-! Keeping both end turns whole gives the sharper endpoint
bound. It prevents two distinct joined banks from meeting at
a site of the ambient development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped BigOperators

variable {V : Type} {D : Distance V} {δ K M n : ℕ}

theorem AlternatingCollarRoute.whole_route_length_bound (R : AlternatingCollarRoute D δ K M n)
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) :
    R.point (2*n+1) ≤ 2*D.d (R.v 0) (R.v (R.point (2*n+1)))+2*(K+2*δ) := by
  let p (i : ℕ) := R.v (R.point (2*i))
  let q (i : ℕ) := R.v (R.point (2*i+1))
  let z := R.v (R.point (2*n+1))
  have step (j : ℕ) (hj : j≤2*n) :
      D.d (R.v (R.point j)) (R.v (R.point (j+1)))=R.point (j+1)-R.point j :=
    R.leg j hj _ _ le_rfl (R.ordered (by omega)) le_rfl
  have bound := long_collar_chain_endpoint_bound δ K M n hyp geo R.region R.convex p q z
    ?inside R.overlap ?enter ?exit ?tail ?wide
  · have sum : ∀ j≤n, (∑ i∈Finset.range j,(D.d (p i) (q i)+D.d (q i) (p (i+1))))=R.point (2*j) := by
      intro j hj
      induction j with
      | zero => simp [R.start]
      | succ j ih =>
        rw [Finset.sum_range_succ,ih (by omega)]
        change R.point (2*j)+(D.d (R.v (R.point (2*j))) (R.v (R.point (2*j+1)))+
          D.d (R.v (R.point (2*j+1))) (R.v (R.point (2*(j+1)))))=R.point (2*(j+1))
        rw [show 2*(j+1)=2*j+1+1 by omega,step (2*j) (by omega),step (2*j+1) (by omega)]
        have l := R.ordered (show 2*j≤2*j+1 by omega)
        have r := R.ordered (show 2*j+1≤2*j+1+1 by omega)
        omega
    rw [sum n le_rfl] at bound
    change R.point (2*n)+D.d (R.v (R.point (2*n))) (R.v (R.point (2*n+1)))≤
      2*D.d (R.v (R.point (2*0))) (R.v (R.point (2*n+1)))+2*(K+2*δ) at bound
    rw [step (2*n) le_rfl,show 2*0=0 by decide,R.start] at bound
    have ordered := R.ordered (show 2*n≤2*n+1 by omega)
    omega
  case inside =>
    intro i hi
    exact ⟨R.inside i hi _ le_rfl (R.ordered (by omega)),R.inside i hi _
      (R.ordered (by omega)) (R.ordered (by omega))⟩
  case enter =>
    intro i hi
    simpa only [p,q,show 2*(i+1)=2*i+2 by omega] using R.corner (2*i) (by omega)
  case exit =>
    intro i hi
    simpa only [p,q,show 2*(i+1)=2*i+1+1 by omega,show 2*i+1+1+1=2*i+1+2 by omega] using
      R.corner (2*i+1) (by omega)
  case tail =>
    intro i last
    simpa only [p,q,z,show 2*i+1+1=2*n by omega,show 2*i+1+2=2*n+1 by omega] using
      R.corner (2*i+1) (by omega)
  case wide =>
    intro i hi
    change collarTurnThreshold δ K M≤D.d (q i) (p (i+1))
    change collarTurnThreshold δ K M≤D.d (R.v (R.point (2*i+1))) (R.v (R.point (2*(i+1))))
    rw [show 2*(i+1)=2*i+1+1 by omega,step (2*i+1) (by omega),
      show 2*i+1+1=2*i+2 by omega]
    exact R.long i hi

theorem AlternatingCollarRoute.endpoints_differ_of_turn (R : AlternatingCollarRoute D δ K M n)
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) (turn : 0<n) :
    R.v 0≠R.v (R.point (2*n+1)) := by
  intro same
  have length := R.whole_route_length_bound hyp geo
  rw [same,D.refl] at length
  have lower := R.long 0 turn
  have last := R.ordered (show 2*0+2≤2*n+1 by omega)
  unfold collarTurnThreshold at lower
  omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.AlternatingCollarRoute.endpoints_differ_of_turn
