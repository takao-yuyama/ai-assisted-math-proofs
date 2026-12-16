import WellNestedWordProblem.MalnormalSpecialQuotients.ClippedLegs
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasigeodesicTracking

/-! Parametrized alternating geodesic routes are quasigeodesic
at arbitrary pairs of indices, including in the middle of a turn. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped BigOperators

variable {V : Type} {D : Distance V}

structure AlternatingCollarRoute (D : Distance V) (δ K M n : ℕ) where
  v : ℕ→V
  point : ℕ→ℕ
  start : point 0 = 0
  ordered : Monotone point
  leg : ∀ i ≤ 2*n, ∀ x y, point i ≤ x → x ≤ y → y ≤ point (i+1) → D.d (v x) (v y) = y-x
  region : ℕ→Set V
  convex : ∀ i < n, Convex D (region i)
  inside : ∀ i < n, ∀ j, point (2*i+1) ≤ j → j ≤ point (2*i+2) → v j ∈ region i
  overlap : ∀ i, i+1 < n → OverlapBound D (region i) (region (i+1)) (4*δ) M
  corner : ∀ i < 2*n, D.d (v (point i)) (v (point (i+1)))+D.d (v (point (i+1))) (v (point (i+2)))≤
    D.d (v (point i)) (v (point (i+2)))+K
  long : ∀ i < n, collarTurnThreshold δ K M ≤ point (2*i+2)-point (2*i+1)

variable {δ K M n : ℕ} (R : AlternatingCollarRoute D δ K M n)

private theorem clip_between_legs (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    {a z l r : ℕ} (ord : a ≤ z) (index : l ≤ r) (valid : r ≤ 2*n)
    (a₀ : R.point l ≤ a) (a₁ : a ≤ R.point (l+1))
    (z₀ : R.point r ≤ z) (z₁ : z ≤ R.point (r+1)) :
    z-a ≤ 2*D.d (R.v a) (R.v z)+2*(K+2*δ)+6*collarTurnThreshold δ K M := by
  let s := l/2
  let t := (r+1)/2-s
  have lower : 2*s ≤ l := by dsimp [s]; omega
  have upper : l ≤ 2*s+1 := by dsimp [s]; omega
  have bound_start : 2*s ≤ r := lower.trans index
  have bound_end : r ≤ 2*(s+t) ∧ 2*(s+t) ≤ r+1 ∧ 2*(s+t) ≤ 2*n := by
    dsimp [s, t]
    omega
  let b (j : ℕ) := R.point (2*s+j)
  let f (j : ℕ) := clipIndex a z (b j)
  have bmono : Monotone b := fun _ _ h => R.ordered (by omega)
  have fmono : Monotone f := (monotone_clipIndex a z).comp bmono
  have f0 : f 0 = a := clipIndex_before ord ((R.ordered (by omega)).trans a₀)
  have fLast : f (2*t+1) = z := clipIndex_after (z₁.trans (R.ordered (by omega)))
  have clipLeg (j : ℕ) (h : j ≤ 2*t) :
      D.d (R.v (f j)) (R.v (f (j+1))) = f (j+1)-f j := by
    apply clipped_leg_distance _ (bmono (by omega)) ord
    intro x y first middle last
    exact R.leg (2*s+j) (by omega) x y first middle (by simpa only [b, ←Nat.add_assoc] using last)
  have clipCorner (j : ℕ) (h : j < 2*t) :
      D.d (R.v (f j)) (R.v (f (j+1)))+D.d (R.v (f (j+1))) (R.v (f (j+2)))≤
        D.d (R.v (f j)) (R.v (f (j+2)))+K := by
    apply clipped_corner_excess _ (bmono (by omega)) (bmono (by omega)) ord
    · exact R.leg (2*s+j) (by omega)
    · simpa only [b, Nat.add_assoc] using R.leg (2*s+j+1) (by omega)
    · simpa only [b, Nat.add_assoc] using R.corner (2*s+j) (by omega)
  let p (i : ℕ) := R.v (f (2*i))
  let q (i : ℕ) := R.v (f (2*i+1))
  have full (i : ℕ) (hi : i < t) (left : l ≤ 2*s+2*i) (right : 2*s+2*i+2 ≤ r) :
      collarTurnThreshold δ K M ≤ D.d (q i) (p (i+1)) := by
    have low : a ≤ b (2*i+1) := a₁.trans (R.ordered (by omega))
    have high : b (2*i+2) ≤ z := (R.ordered (by omega)).trans z₀
    have same₁ : f (2*i+1) = b (2*i+1) :=
      clipIndex_inside low ((bmono (by omega)).trans high)
    have same₂ : f (2*i+2) = b (2*i+2) :=
      clipIndex_inside (low.trans (bmono (by omega))) high
    have distance := clipLeg (2*i+1) (by omega)
    have width := R.long (s+i) (by omega)
    have sameStart : b (2*i+1) = R.point (2*(s+i)+1) := congrArg R.point (by omega)
    have sameEnd : b (2*i+2) = R.point (2*(s+i)+2) := congrArg R.point (by omega)
    change collarTurnThreshold δ K M ≤ D.d (R.v (f (2*i+1))) (R.v (f (2*(i+1))))
    rw [show 2*(i+1) = 2*i+1+1 by omega, distance, same₁]
    rw [show 2*i+1+1=2*i+2 by omega,same₂,sameStart,sameEnd]
    exact width
  have leading (left : l = 2*s+1) : p 0 = q 0 := by
    have same : f 1 = a := clipIndex_before ord (by simpa [b, ←left] using a₀)
    change R.v (f 0) = R.v (f 1)
    rw [f0, same]
  have trailing (right : 2*(s+t) = r+1) : R.v z = p t := by
    have same : f (2*t) = z := clipIndex_after (by simpa [b, show 2*s+2*t = r+1 by omega] using z₁)
    change R.v z = R.v (f (2*t))
    rw [same]
  have whole := clipped_collar_chain_endpoint_bound δ K M t hyp geo (fun i=>R.region (s+i))
    (fun i hi=>R.convex (s+i) (by omega)) p q (R.v z) ?needTurns ?needOverlap ?needEnter ?needExit
    ?needTail ?needLong ?needFirst ?needLast ?needSingle
  · have sums : ∀ m ≤ t, (∑i ∈ Finset.range m, (D.d (p i) (q i)+D.d (q i) (p (i+1)))) = f (2*m)-a := by
      intro m small
      induction m with
      | zero => simp [f0]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have v₁ := clipLeg (2*m) (by omega)
        have v₂ := clipLeg (2*m+1) (by omega)
        have lo : a ≤ f (2*m) := f0 ▸ fmono (Nat.zero_le _)
        have m₁ := fmono (show 2*m ≤ 2*m+1 by omega)
        have m₂ := fmono (show 2*m+1 ≤ 2*m+1+1 by omega)
        change f (2*m)-a+(D.d (R.v (f (2*m))) (R.v (f (2*m+1)))+
          D.d (R.v (f (2*m+1))) (R.v (f (2*(m+1))))) = f (2*(m+1))-a
        rw [show 2*(m+1) = 2*m+1+1 by omega, v₁, v₂]
        omega
    have endDist := clipLeg (2*t) (by omega)
    rw [fLast] at endDist
    rw [sums t le_rfl] at whole
    change f (2*t)-a+D.d (R.v (f (2*t))) (R.v z)≤
      2*D.d (R.v (f 0)) (R.v z)+2*(K+2*δ)+6*collarTurnThreshold δ K M at whole
    rw [f0, endDist] at whole
    have lo : a ≤ f (2*t) := f0 ▸ fmono (Nat.zero_le _)
    have hi : f (2*t) ≤ z := fLast ▸ fmono (show 2*t ≤ 2*t+1 by omega)
    omega
  case needTurns =>
    intro i hi
    have low : a ≤ b (2*i+2) := a₁.trans (R.ordered (by omega))
    have high : b (2*i+1) ≤ z := (R.ordered (by omega)).trans z₀
    have middle := bmono (show 2*i+1 ≤ 2*i+2 by omega)
    have enter : b (2*i+1) ≤ f (2*i+1) ∧ f (2*i+1) ≤ b (2*i+2) := by dsimp [f, clipIndex]; omega
    have exit : b (2*i+1) ≤ f (2*(i+1)) ∧ f (2*(i+1)) ≤ b (2*i+2) := by
      rw [show 2*(i+1) = 2*i+2 by omega]
      dsimp [f, clipIndex]
      omega
    have sameStart : b (2*i+1) = R.point (2*(s+i)+1) := congrArg R.point (by omega)
    have sameEnd : b (2*i+2) = R.point (2*(s+i)+2) := congrArg R.point (by omega)
    rw [sameStart, sameEnd] at enter exit
    exact ⟨R.inside (s+i) (by omega) _ enter.1 enter.2,
      R.inside (s+i) (by omega) _ exit.1 exit.2⟩
  case needOverlap =>
    intro i next
    exact R.overlap (s+i) (by omega)
  case needEnter =>
    intro i valid
    simpa only [p, q, show 2*(i+1) = 2*i+2 by omega] using clipCorner (2*i) (by omega)
  case needExit =>
    intro i valid
    simpa only [p, q, show 2*(i+1) = 2*i+1+1 by omega, show 2*i+1+1+1 = 2*i+1+2 by omega] using clipCorner (2*i+1) (by omega)
  case needTail =>
    intro i same
    have endIndex : 2*i+1+2 = 2*t+1 := by omega
    have midIndex : 2*i+1+1 = 2*t := by omega
    simpa only [p, q, endIndex, midIndex, fLast] using clipCorner (2*i+1) (by omega)
  case needLong =>
    intro i positive next
    exact full i (by omega) (by omega) (by omega)
  case needFirst =>
    intro extra
    by_cases left : l = 2*s+1
    · exact Or.inr (leading left)
    · exact Or.inl (full 0 (by omega) (by omega) (by omega))
  case needLast =>
    intro i positive same
    by_cases right : 2*(s+t) = r+1
    · exact Or.inr (trailing right)
    · exact Or.inl (full i (by omega) (by omega) (by omega))
  case needSingle =>
    intro same
    by_cases left : l = 2*s+1
    · exact Or.inr (Or.inl (leading left))
    by_cases right : 2*(s+t) = r+1
    · exact Or.inr (Or.inr (trailing right))
    exact Or.inl (full 0 (by omega) (by omega) (by omega))

theorem AlternatingCollarRoute.subpath_length_bound (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (a z : ℕ) (ordered : a ≤ z) (inside : z ≤ R.point (2*n+1)) :
    z-a ≤ 2*D.d (R.v a) (R.v z)+2*(K+2*δ)+6*collarTurnThreshold δ K M := by
  by_cases equal : a = z
  · simp [equal]
  obtain ⟨l, hl, a₀, a₁⟩ := index_between_breakpoints R.point a (2*n) (by simp [R.start]) (ordered.trans inside)
  obtain ⟨r, hr, z₀, z₁⟩ := index_between_breakpoints R.point z (2*n) (by simp [R.start]) inside
  have bound : l ≤ r := by
    by_contra! wrong
    have := (R.ordered (show r+1 ≤ l by omega)).trans a₀
    omega
  exact clip_between_legs R hyp geo ordered bound hr a₀ a₁ z₀ z₁

def AlternatingCollarRoute.quasigeodesic (hyp : Rips.FourPoint D δ) (geo : Geodesic D) :
    WellNestedWordProblem.MalnormalSpecialQuotients.Tracking.QuasiPath D 1 (2+2*(K+2*δ)+6*collarTurnThreshold δ K M) where
  n := R.point (2*n+1)
  v := R.v
  step i hi := by
    obtain ⟨k, hk, left, right⟩ := index_strictly_before_breakpoint R.point i (2*n) (by simp [R.start]) hi
    rw [R.leg k hk i (i+1) left (by omega) (by omega)]
    omega
  parameter i j ij hj := by
    have bound := R.subpath_length_bound hyp geo i j ij hj
    have d : 2*D.d (R.v i) (R.v j)≤
        (2+2*(K+2*δ)+6*collarTurnThreshold δ K M)*D.d (R.v i) (R.v j) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.AlternatingCollarRoute.subpath_length_bound
