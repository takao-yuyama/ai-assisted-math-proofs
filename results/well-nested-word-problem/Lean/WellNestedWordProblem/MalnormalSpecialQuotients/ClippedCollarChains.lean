import WellNestedWordProblem.MalnormalSpecialQuotients.LongCollarChain

/-! A route may start or finish part way through a turn. A short
end turn can be removed at bounded cost, after which the estimate
for whole long turns applies to the remaining chain. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped BigOperators

variable {V : Type} {D : Distance V}

def collarTurnThreshold (δ K M : ℕ) : ℕ :=
  2*(K+(4*(2*K+δ)+4*δ+2*M+4)+3*δ+1)

private theorem collar_chain_with_short_last_turn
    (δ K M n : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D) (C : ℕ→Set V)
    (convex : ∀ i<n,Convex D (C i)) (p q : ℕ→V) (last : V)
    (turns : ∀ i<n,q i∈C i ∧ p (i+1)∈C i)
    (overlap : ∀ i,i+1<n → OverlapBound D (C i) (C (i+1)) (4*δ) M)
    (enter : ∀ i<n,D.d (p i) (q i)+D.d (q i) (p (i+1))≤D.d (p i) (p (i+1))+K)
    (exit : ∀ i,i+1<n → D.d (q i) (p (i+1))+D.d (p (i+1)) (q (i+1))≤D.d (q i) (q (i+1))+K)
    (tail : ∀ i,i+1=n → D.d (q i) (p n)+D.d (p n) last≤D.d (q i) last+K)
    (long : ∀ i,i+1<n → collarTurnThreshold δ K M≤D.d (q i) (p (i+1)))
    (lastTurn : ∀ i,i+1=n → collarTurnThreshold δ K M≤D.d (q i) (p (i+1)) ∨ last=p n) :
    (∑ i∈Finset.range n,(D.d (p i) (q i)+D.d (q i) (p (i+1))))+D.d (p n) last≤
      2*D.d (p 0) last+2*(K+2*δ)+3*collarTurnThreshold δ K M := by
  by_cases large : ∀ i<n,collarTurnThreshold δ K M≤D.d (q i) (p (i+1))
  · exact (long_collar_chain_endpoint_bound δ K M n hyp geo C convex p q last turns overlap enter exit tail large).trans
      (Nat.le_add_right ..)
  · push Not at large
    obtain ⟨i,valid,short⟩ := large
    have eq : i+1=n := by
      by_contra unequal
      exact short.not_ge (long i (by omega))
    subst n
    obtain wide|ended := lastTurn i rfl
    · exact (short.not_ge wide).elim
    subst last
    have path := long_collar_chain_endpoint_bound δ K M i hyp geo C (fun j hj => convex j (by omega))
      p q (q i) (fun j hj => turns j (by omega)) (fun j hj => overlap j (by omega))
      (fun j hj => enter j (by omega)) (fun j hj => exit j (by omega))
      (fun j hj => by simpa only [hj] using exit j (by omega)) (fun j hj => long j (by omega))
    rw [Finset.sum_range_succ,D.refl]
    have distance := D.triangle (p 0) (p (i+1)) (q i)
    rw [D.symm (p (i+1)) (q i)] at distance
    omega

theorem clipped_collar_chain_endpoint_bound
    (δ K M n : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D) (C : ℕ→Set V)
    (convex : ∀ i<n,Convex D (C i)) (p q : ℕ→V) (last : V)
    (turns : ∀ i<n,q i∈C i ∧ p (i+1)∈C i)
    (overlap : ∀ i,i+1<n → OverlapBound D (C i) (C (i+1)) (4*δ) M)
    (enter : ∀ i<n,D.d (p i) (q i)+D.d (q i) (p (i+1))≤D.d (p i) (p (i+1))+K)
    (exit : ∀ i,i+1<n → D.d (q i) (p (i+1))+D.d (p (i+1)) (q (i+1))≤D.d (q i) (q (i+1))+K)
    (tail : ∀ i,i+1=n → D.d (q i) (p n)+D.d (p n) last≤D.d (q i) last+K)
    (long : ∀ i, 0 < i → i+1<n → collarTurnThreshold δ K M≤D.d (q i) (p (i+1)))
    (firstTurn : 1<n → collarTurnThreshold δ K M≤D.d (q 0) (p 1) ∨ p 0=q 0)
    (lastTurn : ∀ i,0 < i → i+1=n → collarTurnThreshold δ K M≤D.d (q i) (p (i+1)) ∨ last=p n)
    (single : n=1 → collarTurnThreshold δ K M≤D.d (q 0) (p 1) ∨ p 0=q 0 ∨ last=p n) :
    (∑ i∈Finset.range n,(D.d (p i) (q i)+D.d (q i) (p (i+1))))+D.d (p n) last≤
      2*D.d (p 0) last+2*(K+2*δ)+6*collarTurnThreshold δ K M := by
  by_cases one : n=1
  · subst n
    rcases single rfl with wide|same|same
    · have bound := long_collar_chain_endpoint_bound δ K M 1 hyp geo C convex p q last
        turns overlap enter exit tail (fun j hj => by
          obtain rfl : j=0 := by omega
          exact wide)
      omega
    · have hinge := tail 0 rfl
      rw [Finset.sum_range_one,same,D.refl,zero_add,Nat.zero_add]
      omega
    · have hinge := enter 0 Nat.zero_lt_one
      rw [same,Finset.sum_range_one,D.refl,add_zero,Nat.zero_add]
      simp only [Nat.zero_add] at hinge
      omega
  have finishLast (i : ℕ) (end_ : i+1=n) :
      collarTurnThreshold δ K M≤D.d (q i) (p (i+1)) ∨ last=p n :=
    lastTurn i (by omega) end_
  by_cases full : ∀ i,i+1<n → collarTurnThreshold δ K M≤D.d (q i) (p (i+1))
  · have bound := collar_chain_with_short_last_turn δ K M n hyp geo C convex p q last
      turns overlap enter exit tail full finishLast
    omega
  · push Not at full
    obtain ⟨i,inside,short⟩ := full
    have zero : i=0 := by
      by_contra no
      exact short.not_ge (long i (by omega) inside)
    subst i
    obtain wide|began := firstTurn (by omega)
    · exact (short.not_ge wide).elim
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    let p' (j : ℕ) := p (j+1)
    let q' (j : ℕ) := q (j+1)
    let C' (j : ℕ) := C (j+1)
    have reduced := collar_chain_with_short_last_turn δ K M k hyp geo C'
      (fun j hj => convex (j+1) (by omega)) p' q' last
      (fun j hj => turns (j+1) (by omega)) (fun j hj => overlap (j+1) (by omega))
      (fun j hj => enter (j+1) (by omega)) (fun j hj => exit (j+1) (by omega))
      (fun j hj => tail (j+1) (by omega)) (fun j hj => long (j+1) (by omega) (by omega))
      (fun j hj => finishLast (j+1) (by omega))
    change (∑ i∈Finset.range k,(D.d (p (i+1)) (q (i+1))+D.d (q (i+1)) (p (i+1+1))))+
      D.d (p (k+1)) last≤2*D.d (p 1) last+2*(K+2*δ)+3*collarTurnThreshold δ K M at reduced
    rw [Finset.sum_range_succ',began,D.refl,zero_add]
    simp only [Nat.zero_add,Nat.succ_eq_add_one] at short ⊢
    have distance := D.triangle (p 1) (q 0) last
    rw [D.symm (p 1) (q 0)] at distance
    omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.clipped_collar_chain_endpoint_bound
