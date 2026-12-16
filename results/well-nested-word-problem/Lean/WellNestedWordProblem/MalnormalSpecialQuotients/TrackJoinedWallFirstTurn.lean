import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedCollarWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCollarTracking
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarTrackedWindows

/-! A geodesic meeting two distinct banks of one joined wall
tracks the first turn of a shortest itinerary. This gives a
turn attached to the first bank with tracked points in the
actual interval between the two encounters. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V W T I : Type} {D : Distance V} {δ M : ℕ}

theorem BankTurnGeometry.first_turn_track_between_two_banks (S : BankTurnGeometry D W T I δ M)
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) {κ H : ℕ}
    (track : CollarRouteTracking D δ M κ)
    (tall : ∀ {a b t},a ≠ b → S.attach a t → S.attach b t →
      ∀ x ∈ S.bank a ∩ S.turn t, ∀ y ∈ S.turn t ∩ S.bank b,H ≤ D.d x y)
    (p : Arc D) {u v : ℕ} (uv : u ≤ v) (valid : v ≤ p.n)
    {first last : W} (same : S.SameWall first last) (different : first ≠ last)
    (start : p.v u ∈ S.bank first) (stop : p.v v ∈ S.bank last) :
    ∃ (t : T) (q : Arc D), S.attach first t ∧ q.first ∈ S.bank first ∧ H ≤ q.n ∧
      (∀ j ≤ q.n,q.v j ∈ S.turn t) ∧
      ∀ j ≤ q.n,∃ i,u ≤ i ∧ i ≤ v ∧ D.d (q.v j) (p.v i) ≤ κ := by
  obtain ⟨n,P,R,atStart,atStop,regions,_,noRepeat,joints⟩ := S.route hyp geo same start stop
  have steps : 0 < n := by
    by_contra! zero
    obtain rfl : n = 0 := by omega
    exact different (P.start.symm.trans P.finish)
  let t := P.turn 0 steps
  let legStart := R.point 1
  let legStop := R.point 2
  have span : legStart ≤ legStop := R.ordered (by omega)
  have beyond : legStop ≤ R.point (2 * n + 1) := R.ordered (by omega)
  let q : Arc D := {
    n := legStop - legStart
    v := fun j=>R.v (legStart+j)
    iso := by
      intro i j ij h
      change j ≤ legStop-legStart at h
      have left_ : legStart ≤ legStart+i := by omega
      have middle : legStart+i ≤ legStart+j := by omega
      have right_ : legStart+j ≤ legStop := by omega
      exact (R.leg 1 (by omega) _ _ left_ middle right_).trans (by omega) }
  have pair := P.attaches 0 steps
  have joined := joints 0 steps
  rw [P.start] at pair joined
  have distance := tall (noRepeat 0 steps) (P.attaches 0 steps).1 (P.attaches 0 steps).2
    _ (joints 0 steps).1 _ (joints 0 steps).2
  have distanceEq := R.leg 1 (by omega) legStart legStop le_rfl span le_rfl
  refine ⟨t,q,pair.1,?_,?_,?_,?_⟩
  · change R.v (legStart+0) ∈ S.bank first
    simpa only [Nat.add_zero] using joined.1.1
  · change H ≤ legStop-legStart
    exact distance.trans_eq distanceEq
  · intro j hj
    change R.v (legStart+j) ∈ S.turn t
    rw [←regions 0 steps]
    have low : legStart≤legStart+j := by omega
    have high : legStart+j≤legStop := by
      change j ≤ legStop-legStart at hj
      omega
    exact R.inside 0 steps _ low high
  · intro j hj
    let a := Arc.window p u v uv valid
    have firstEq : a.first = R.v 0 := (Arc.window_first p u v uv valid).trans atStart.symm
    have lastEq : a.last = R.v (R.point (2*n+1)) := (Arc.window_last p u v uv valid).trans atStop.symm
    have read : legStart+j ≤ R.point (2*n+1) := by change j ≤ legStop-legStart at hj; omega
    obtain ⟨i,ih,near⟩ := track n R a firstEq lastEq (legStart+j) read
    change i ≤ v-u at ih
    exact ⟨u+i,by omega,by omega,near⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.first_turn_track_between_two_banks
