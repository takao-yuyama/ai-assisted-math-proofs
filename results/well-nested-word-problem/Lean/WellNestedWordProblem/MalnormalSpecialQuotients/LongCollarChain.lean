import WellNestedWordProblem.MalnormalSpecialQuotients.ShortCollarBridge
import WNGeometryBrokenGeodesic

/-! Uniform bounded overlap of consecutive collars and sufficiently
long turns give a linear lower bound on endpoint distance along an
alternating route. Intervening hyperplane pieces may be short. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.Geometry.BrokenGeodesic
open scoped BigOperators
variable {V : Type} {D : Distance V}

theorem long_collar_chain_endpoint_bound
    (δ K M n : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D) (C : ℕ→Set V)
    (convex : ∀ i<n,Convex D (C i)) (p q : ℕ→V) (last : V)
    (turns : ∀ i<n,q i∈C i ∧ p (i+1)∈C i)
    (overlap : ∀ i,i+1<n → OverlapBound D (C i) (C (i+1)) (4*δ) M)
    (enter : ∀ i<n,D.d (p i) (q i)+D.d (q i) (p (i+1))≤D.d (p i) (p (i+1))+K)
    (exit : ∀ i,i+1<n → D.d (q i) (p (i+1))+D.d (p (i+1)) (q (i+1))≤D.d (q i) (q (i+1))+K)
    (tail : ∀ i,i+1=n → D.d (q i) (p n)+D.d (p n) last≤D.d (q i) last+K) :
    let P := 4*(2*K+δ)+4*δ+2*M+4
    (∀ i<n,2*(K+P+3*δ+1)≤D.d (q i) (p (i+1))) →
    (∑ i∈Finset.range n,(D.d (p i) (q i)+D.d (q i) (p (i+1))))+D.d (p n) last≤
      2*D.d (p 0) last+2*(K+2*δ) := by
  intro P long
  let b := fun _ : ℕ => P+δ
  have bend : Corners D p b n := by
    intro i valid
    have hi : i<n := by omega
    have hn : i+1<n := by omega
    have second := long_or_short_collar_bridge δ K M hyp geo
      (convex i hi) (convex (i+1) hn) (overlap i hn)
      (turns i hi).1 (turns i hi).2 (turns (i+1) hn).1 (turns (i+1) hn).2 (exit i hn) (enter (i+1) hn)
    change D.d (q i) (p (i+1))+D.d (p (i+1)) (q (i+1))+D.d (q (i+1)) (p (i+2))≤
      D.d (q i) (p (i+2))+P at second
    have h : D.d (q i) (p (i+1))+D.d (p (i+1)) (p (i+2))≤D.d (q i) (p (i+2))+P := by
      have tri := D.triangle (p (i+1)) (q (i+1)) (p (i+2))
      omega
    have estimate := corner_bound_across_long_leg δ hyp (enter i hi) h (by have :=long i hi;omega)
    simpa only [b,Nat.add_assoc] using estimate
  have wide : Gaps D δ p b n := by
    intro i hi
    have length := long i hi
    have local_ := enter i hi
    dsimp [b]
    omega
  have accumulated (j : ℕ) (hj : j≤n) :
      (∑ i∈Finset.range j,(D.d (p i) (q i)+D.d (q i) (p (i+1))))≤2*D.d (p 0) (p j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j<n := by omega
      have prev := ih (by omega)
      have arrive := enter j hj'
      have distance := prefix_bound δ hyp p b n bend wide j hj'
      have long_ := long j hj'
      rw [Finset.sum_range_succ]
      dsimp [b] at distance
      omega
  by_cases zero : n=0
  · subst n
    simp
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have readTail := tail i rfl
  change D.d (q i) (p (i+1))+D.d (p (i+1)) last≤D.d (q i) last+K at readTail
  have arrive := enter i (by omega)
  have length := long i (by omega)
  have step := corner_bound_across_long_leg δ hyp arrive readTail (by omega)
  have distance := prefix_bound δ hyp p b (i+1) bend wide i (by omega)
  dsimp [b] at distance
  have near : D.d (p 0) (p (i+1))+D.d (p (i+1)) last≤D.d (p 0) last+(K+δ)+δ := by
    apply corner_bound_across_long_leg δ hyp (b:=p i) (A:=P+2*δ) (B:=K+δ)
    · omega
    · omega
    · omega
  have before := accumulated (i+1) le_rfl
  change (∑ j∈Finset.range (i+1),(D.d (p j) (q j)+D.d (q j) (p (j+1))))+D.d (p (i+1)) last≤
    2*D.d (p 0) last+2*(K+2*δ)
  omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.long_collar_chain_endpoint_bound
