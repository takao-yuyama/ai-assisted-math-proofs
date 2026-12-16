import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedCollarWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasigeodesicTracking

/-! The union of banks in a joined wall is quasiconvex when
every participating turn stays uniformly close to its banks.
The bound comes from the same alternating routes used for
linear separation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open Relation WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

variable {V W T I : Type} {D : Distance V} {δ M : ℕ}
variable (S : BankTurnGeometry D W T I δ M)

def BankTurnGeometry.joinedBankSupport (c : S.Wall) : Set V :=
  {x | ∃ w,S.wallClass w=c ∧ x∈S.bank w}

theorem BankTurnGeometry.joined_bank_support_quasiconvex_of_turn_distance
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (B : ℕ)
    (turnNear : ∀ {t w},S.attach w t → ∀ x∈S.turn t,
      ∃ y∈S.joinedBankSupport (S.wallClass w),D.d x y≤B) :
    ∃ Q : ℕ,∀ c : S.Wall,SetConvex D (S.joinedBankSupport c) Q := by
  let K := 2*δ+1
  obtain ⟨κ,uniform⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.Tracking.geodesic_tracks_uniform δ 1
      (2+2*(K+2*δ)+6*collarTurnThreshold δ K M)
  refine ⟨κ+B,?_⟩
  intro c a ⟨first,chFirst,atFirst⟩ ⟨last,chLast,atLast⟩ j jn
  have same := S.wall_class_eq_iff.mp (chFirst.trans chLast.symm)
  obtain ⟨n,P,R,firstEq,lastEq,regions,_,_,joints⟩ := S.route hyp geo same atFirst atLast
  have classAt (i : ℕ) (hi : i≤n) : S.wallClass (P.bank i)=c := by
    induction i with
    | zero => rwa [P.start]
    | succ i ih =>
      obtain ⟨left,right⟩ := P.attaches i (by omega)
      exact (S.wall_class_of_common_turn right left).trans (ih (by omega))
  have supportAt (i : ℕ) (valid : i ≤ R.point (2*n+1)) :
      ∃ u∈S.joinedBankSupport c,D.d (R.v i) u≤B := by
    obtain ⟨j,jn,lo,hi⟩ := index_between_breakpoints R.point i (2*n) (by rw [R.start]; omega) valid
    let k := j/2
    by_cases even : j%2=0
    · have eq : j=2*k := by dsimp [k]; omega
      have kn : k≤n := by omega
      have leftAt : R.v (R.point (2*k))∈S.bank (P.bank k) := by
        cases hk : k with
        | zero => simpa only [Nat.mul_zero,R.start,P.start,firstEq] using atFirst
        | succ l =>
          have inside : l < n := by omega
          simpa only [show 2*(l+1)=2*l+2 by omega] using (joints l inside).2.2
      have rightAt : R.v (R.point (2*k+1))∈S.bank (P.bank k) := by
        by_cases hk : k < n
        · exact (joints k hk).1.1
        · obtain rfl : k=n := by omega
          simpa only [P.finish,lastEq] using atLast
      have lower : R.point (2*k) ≤ i := eq ▸ lo
      have upper : i ≤ R.point (2*k+1) := eq ▸ hi
      have inside : R.v i∈S.bank (P.bank k) := by
        apply S.bankConvex _ _ leftAt _ rightAt
        rw [R.leg (2*k) (by omega) _ _ le_rfl lower upper,
          R.leg (2*k) (by omega) _ _ lower upper le_rfl,
          R.leg (2*k) (by omega) _ _ le_rfl (lower.trans upper) le_rfl]
        omega
      exact ⟨R.v i,⟨P.bank k,classAt k kn,inside⟩,by rw [D.refl]; omega⟩
    · have eq : j=2*k+1 := by dsimp [k]; omega
      have kn : k < n := by omega
      have lower : R.point (2*k+1) ≤ i := eq ▸ lo
      have next : j+1=2*k+2 := by omega
      have last : i ≤ R.point (2*k+2) := next ▸ hi
      have inside := R.inside k kn i lower last
      rw [regions k kn] at inside
      obtain ⟨y,atY,near⟩ := turnNear (P.attaches k kn).1 _ inside
      exact ⟨y,(classAt k kn.le) ▸ atY,near⟩
  have eq1 : a.first=R.v 0 := firstEq.symm
  have eq2 : a.last=R.v (R.point (2*n+1)) := lastEq.symm
  obtain ⟨i,inside,close⟩ := uniform D hyp (R.quasigeodesic hyp geo) a eq1 eq2 j jn
  obtain ⟨u,onBank,near⟩ := supportAt i inside
  exact ⟨u,onBank,(D.triangle _ _ _).trans (Nat.add_le_add close near)⟩

theorem BankTurnGeometry.joined_bank_support_quasiconvex
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (B : ℕ)
    (turnNear : ∀ {t w},S.attach w t → ∀ x∈S.turn t,
      ∃ u y,S.attach u t ∧ y∈S.bank u ∧ D.d x y≤B) :
    ∃ Q : ℕ,∀ c : S.Wall,SetConvex D (S.joinedBankSupport c) Q := by
  apply S.joined_bank_support_quasiconvex_of_turn_distance hyp geo B
  intro t w attach x hx
  obtain ⟨u,y,rel,atY,near⟩ := turnNear attach x hx
  exact ⟨y,⟨u,S.wall_class_of_common_turn rel attach,atY⟩,near⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.joined_bank_support_quasiconvex

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.joined_bank_support_quasiconvex_of_turn_distance
