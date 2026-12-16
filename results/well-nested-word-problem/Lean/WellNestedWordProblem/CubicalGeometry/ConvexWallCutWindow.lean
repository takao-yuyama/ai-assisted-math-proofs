import WellNestedWordProblem.CubicalGeometry.RobustCollarCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.GateNearIntersection

/-! A two-sided convex cut that separates the endpoints of a
geodesic interval occurs at exactly one of its unit edges. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

variable {V : Type} {D : Distance V}

private theorem arc_between (p : Arc D) {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (valid : k ≤ p.n) :
    D.d (p.v i) (p.v j)+D.d (p.v j) (p.v k)=D.d (p.v i) (p.v k) := by
  rw [p.iso i j ij (jk.trans valid),p.iso j k jk valid,p.iso i k (ij.trans jk) valid]
  omega

theorem convex_sign_changes_at_most_once (side : V→Bool) (convex : ∀ b,Convex D {u | side u=b})
    (p : Arc D) {i j : ℕ} (iv : i < p.n) (jv : j < p.n)
    (a : side (p.v i)≠side (p.v (i+1))) (b : side (p.v j)≠side (p.v (j+1))) : i=j := by
  have ordered {k l : ℕ} (lt : k < l) (lv : l < p.n)
      (crossK : side (p.v k)≠side (p.v (k+1))) (crossL : side (p.v l)≠side (p.v (l+1))) : False := by
    by_cases h : side (p.v k)=side (p.v l)
    · exact crossK (convex _ (p.v k) rfl (p.v l) h.symm (p.v (k+1))
        (arc_between p (by omega) (by omega) (by omega))).symm
    · have same : side (p.v k)=side (p.v (l+1)) := by
        revert h crossL
        cases side (p.v k) <;> cases side (p.v l) <;> cases side (p.v (l+1)) <;> simp
      exact crossK (convex _ (p.v k) rfl (p.v (l+1)) same.symm (p.v (k+1))
        (arc_between p (by omega) (by omega) (by omega))).symm
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (ordered lt jv a b).elim
  · exact eq
  · exact (ordered gt iv b a).elim

theorem convex_sign_unique_cut_in_window (side : V→Bool) (convex : ∀ b,Convex D {u | side u=b})
    (p : Arc D) {l r : ℕ} (lr : l ≤ r) (valid : r ≤ p.n) (separated : side (p.v l)≠side (p.v r)) :
    ∃ k,l ≤ k ∧ k < r ∧ side (p.v k)≠side (p.v (k+1)) ∧
      ∀ i < p.n,side (p.v i)≠side (p.v (i+1)) → i=k := by
  have hit (j : ℕ) (lj : l ≤ j) (diff : side (p.v l)≠side (p.v j)) :
      ∃ k,l ≤ k ∧ k < j ∧ side (p.v k)≠side (p.v (k+1)) := by
    induction j with
    | zero =>
      obtain rfl : l=0 := by omega
      exact (diff rfl).elim
    | succ j ih =>
      by_cases first : side (p.v l)=side (p.v j)
      · have lt : l < j+1 := by
          by_contra! no
          obtain rfl : l=j+1 := by omega
          exact diff rfl
        exact ⟨j,by omega,by omega,fun e=>diff (first.trans e)⟩
      · have lj' : l ≤ j := by
          by_contra! no
          obtain rfl : l=j+1 := by omega
          exact diff rfl
        obtain ⟨k,kl,kr,cross⟩ := ih lj' first
        exact ⟨k,kl,by omega,cross⟩
  obtain ⟨k,kl,kr,cross⟩ := hit r lr separated
  exact ⟨k,kl,kr,cross,fun i iv other=>convex_sign_changes_at_most_once side convex p iv (kr.trans_le valid) other cross⟩

end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.convex_sign_unique_cut_in_window
