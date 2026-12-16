import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCollarPaths
import WellNestedWordProblem.MalnormalSpecialQuotients.LongTurnsNoBacktracking

/-! A parameterized collar route tracks every geodesic between
its endpoints. If both endpoints lie in a convex collar, the
overlap bound prevents it from turning through other collars. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V I : Type} {D : Distance V} {δ K M n : ℕ}
variable (R : AlternatingCollarRoute D δ K M n)

def CollarRouteTracking (D : Distance V) (δ M κ : ℕ) : Prop :=
  ∀ n (R : AlternatingCollarRoute D δ (2 * δ + 1) M n) (a : Arc D),
    a.first = R.v 0 → a.last = R.v (R.point (2 * n + 1)) →
    ∀ j ≤ R.point (2 * n + 1), ∃ i ≤ a.n, D.d (R.v j) (a.v i) ≤ κ

theorem alternating_collar_routes_track_uniform (δ K M : ℕ) :
    ∃ κ : ℕ,∀ {U : Type} (D : Distance U),Rips.FourPoint D δ → Geodesic D → ∀ n (R : AlternatingCollarRoute D δ K M n) (a : Arc D),
      a.first=R.v 0 → a.last=R.v (R.point (2*n+1)) →
      ∀ j≤R.point (2*n+1),∃ i≤a.n,D.d (R.v j) (a.v i)≤κ := by
  obtain ⟨κ,all⟩ := Tracking.tracks_uniform δ 1
    (2+2*(K+2*δ)+6*collarTurnThreshold δ K M)
  exact ⟨κ,fun D hyp geo _ R a start finish j valid=>all D hyp (R.quasigeodesic hyp geo) a start finish j valid⟩

theorem alternating_collar_routes_track (hyp : Rips.FourPoint D δ) (geo : Geodesic D) :
    ∃ κ : ℕ,∀ n (R : AlternatingCollarRoute D δ K M n) (a : Arc D),
      a.first=R.v 0 → a.last=R.v (R.point (2*n+1)) →
      ∀ j≤R.point (2*n+1),∃ i≤a.n,D.d (R.v j) (a.v i)≤κ := by
  obtain ⟨κ,uniform⟩ := alternating_collar_routes_track_uniform δ K M
  exact ⟨κ,uniform D hyp geo⟩

theorem no_backtracking_of_tracked_collar_routes {κ : ℕ}
    (geo : Geodesic D)
    (track : ∀ n (R : AlternatingCollarRoute D δ K M n) (a : Arc D),
      a.first=R.v 0 → a.last=R.v (R.point (2*n+1)) →
      ∀ j≤R.point (2*n+1),∃ i≤a.n,D.d (R.v j) (a.v i)≤κ) :
    ∀ n (R : AlternatingCollarRoute D δ K M n) (C : I→Set V)
      (label : ℕ→I) (atCollar : I) (radius : ℕ),
      (∀ i<n,R.region i⊆C (label i)) →
      (∀ i,i+1<n → label i≠label (i+1)) →
      (∀ i<n,radius<R.point (2*i+2)-R.point (2*i+1)) →
      (∀ i,i≠atCollar → OverlapBound D (C i) (C atCollar) κ radius) →
      Convex D (C atCollar) → R.v 0∈C atCollar →
      R.v (R.point (2*n+1))∈C atCollar → n≤1 ∧ (∀ j<n,label j=atCollar) := by
  intro n R C label atCollar radius region different long overlap convex first last
  obtain ⟨target,start,finish,_⟩ := geo (R.v 0) (R.v (R.point (2*n+1)))
  have contained (j : ℕ) (valid : j≤target.n) : target.v j∈C atCollar := by
    apply convex _ (start.symm ▸ first) _ (finish.symm ▸ last)
    rw [target.from_first j valid,target.to_last j valid,target.endpoints]
    omega
  have force (i : ℕ) (hi : i<n) : label i=atCollar := by
    by_contra no
    let a := R.point (2*i+1)
    let b := R.point (2*i+2)
    have starts : a≤b := R.ordered (by omega)
    have ends : b≤R.point (2*n+1) := R.ordered (by omega)
    have near {j : ℕ} (lower : a≤j) (upper : j≤b) :
        R.v j∈Superconvex.neighborhood D (C (label i)) κ∩Superconvex.neighborhood D (C atCollar) κ := by
      obtain ⟨k,hk,close⟩ := track n R target start finish j (upper.trans ends)
      have own : R.v j∈C (label i) := region i hi (R.inside i hi j lower upper)
      exact ⟨⟨R.v j,own,by simp [D.refl]⟩,⟨target.v k,contained k hk,close⟩⟩
    have small := overlap (label i) no _ (near le_rfl starts) _ (near starts le_rfl)
    rw [R.leg (2*i+1) (by omega) a b le_rfl starts (by rw [show 2*i+1+1=2*i+2 by omega])] at small
    exact (long i hi).not_ge small
  refine ⟨?_,force⟩
  by_contra! more
  exact different 0 (by omega) ((force 0 (by omega)).trans (force 1 (by omega)).symm)

theorem no_backtracking_of_alternating_collar_routes
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) :
    ∃ κ : ℕ,∀ n (R : AlternatingCollarRoute D δ K M n) (C : I→Set V)
      (label : ℕ→I) (atCollar : I) (radius : ℕ),
      (∀ i<n,R.region i⊆C (label i)) →
      (∀ i,i+1<n → label i≠label (i+1)) →
      (∀ i<n,radius<R.point (2*i+2)-R.point (2*i+1)) →
      (∀ i,i≠atCollar → OverlapBound D (C i) (C atCollar) κ radius) →
      Convex D (C atCollar) → R.v 0∈C atCollar →
      R.v (R.point (2*n+1))∈C atCollar → n≤1 ∧ (∀ j<n,label j=atCollar) := by
  obtain ⟨κ,track⟩ := alternating_collar_routes_track (K:=K) (M:=M) hyp geo
  exact ⟨κ,no_backtracking_of_tracked_collar_routes geo track⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.no_backtracking_of_alternating_collar_routes
