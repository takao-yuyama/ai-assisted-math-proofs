import WellNestedWordProblem.MalnormalSpecialQuotients.CollarWindowOverlap

/-! Place a sufficiently long first turn on the geodesic being
tracked. After the initial carrier contact, points deep enough
in the turn occur in order, with a controlled window for a
horizontal second wall and padding on both sides. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V : Type} {D : Distance V}

def Arc.window (p : Arc D) (left right : ℕ) (order : left ≤ right) (valid : right ≤ p.n) : Arc D where
  n := right - left
  v j := p.v (left + j)
  iso i j h bound := by
    rw [p.iso (left + i) (left + j) (by omega) (by omega)]
    omega

theorem Arc.window_first (p : Arc D) (left right : ℕ) (order : left ≤ right) (valid : right ≤ p.n) :
    (window p left right order valid).first=p.v left := by
  simp [window,TriangleCore.Arc.first]

theorem Arc.window_last (p : Arc D) (left right : ℕ) (order : left ≤ right) (valid : right ≤ p.n) :
    (window p left right order valid).last=p.v right := by
  simp [window,TriangleCore.Arc.last,Nat.add_sub_of_le order]

theorem tracked_contact_distortion (p q : Arc D) (κ : ℕ)
    {s k i : ℕ} (valid : i ≤ q.n)
    (start : D.d q.first (p.v s) ≤ κ) (near : D.d (q.v i) (p.v k) ≤ κ) :
    i ≤ D.d (p.v s) (p.v k) + 2 * κ ∧ D.d (p.v s) (p.v k) ≤ i + 2 * κ := by
  have meter := q.from_first i valid
  have sa := D.triangle q.first (p.v s) (q.v i)
  have se := D.triangle (p.v s) (p.v k) (q.v i)
  have ua := D.triangle (p.v s) q.first (p.v k)
  have ue := D.triangle q.first (q.v i) (p.v k)
  rw [D.symm (p.v k) (q.v i)] at se
  rw [D.symm (p.v s) q.first] at ua
  omega

theorem tracked_turn_point_occurs_after_contact (p q : Arc D) (κ : ℕ)
    {mid right s k i : ℕ} (valid : i ≤ q.n) (sv : s ≤ p.n) (kv : k ≤ p.n)
    (first : s ≤ right) (later : mid ≤ k) (depth : right - mid + 2 * κ < i)
    (start : D.d q.first (p.v s) ≤ κ) (near : D.d (q.v i) (p.v k) ≤ κ) :
    s < k ∧ i ≤ k - s + 2 * κ ∧ k - s ≤ i + 2 * κ := by
  have read := tracked_contact_distortion p q κ valid start near
  have order : s < k := by
    by_contra! back
    rw [D.symm,p.iso k s back sv] at read
    omega
  rw [p.iso s k order.le kv] at read
  exact ⟨order,read⟩

theorem padded_first_turn_window {H C : Set V} (gatedH : Gated D H)
    (p q : Arc D) (κ padding width : ℕ) {left mid right : ℕ}
    (lm : left ≤ mid) (mr : mid ≤ right) (rv : right ≤ p.n)
    (met : p.v mid∈H) (farL : p.v left∉Superconvex.neighborhood D H κ) (farR : p.v right∉Superconvex.neighborhood D H κ)
    (first : q.first∈H) (within : ∀ j ≤ q.n, q.v j∈C)
    (track : ∀ j ≤ q.n, ∃ i, mid ≤ i ∧ i ≤ p.n ∧ D.d (q.v j) (p.v i) ≤ κ)
    (width_ : 4 * κ < width) :
    let l := right - mid + 2 * κ + padding + 1
    let r := l + width
    r + 4 * κ + padding ≤ q.n →
    ∃ (s u v t : ℕ), t ≤ p.n ∧ mid ≤ s ∧ s + padding ≤ u ∧ u < v ∧ v + padding ≤ t ∧
      v ≤ right + r + 2 * κ ∧
      p.v s∈Superconvex.neighborhood D C κ ∧ p.v t∈Superconvex.neighborhood D C κ ∧
      D.d (q.v l) (p.v u) ≤ κ ∧ D.d (q.v r) (p.v v) ≤ κ := by
  let l := right - mid + 2 * κ + padding + 1
  let r := l + width
  change r + 4 * κ + padding ≤ q.n → ∃ s u v t : ℕ,t ≤ p.n ∧ mid ≤ s ∧ s + padding ≤ u ∧ u < v ∧ v + padding ≤ t ∧ v ≤ right + r + 2 * κ ∧
    p.v s∈Superconvex.neighborhood D C κ ∧ p.v t∈Superconvex.neighborhood D C κ ∧
    D.d (q.v l) (p.v u) ≤ κ ∧ D.d (q.v r) (p.v v) ≤ κ
  intro long
  have lv : l ≤ q.n := by dsimp [r] at long; omega
  have rr : r ≤ q.n := by omega
  obtain ⟨s,ms,sv,nearS⟩ := track 0 (Nat.zero_le _)
  obtain ⟨u,mu,uv,nearU⟩ := track l lv
  obtain ⟨v,mv,vv,nearV⟩ := track r rr
  obtain ⟨t,mt,tv,nearT⟩ := track q.n le_rfl
  have hit : p.v s∈Superconvex.neighborhood D H κ := ⟨q.first,first,by rw [D.symm]; exact nearS⟩
  have sRange := contact_index_within_wall_window gatedH p κ lm mr rv sv met farL farR hit
  have report {i k : ℕ} (qi : i ≤ q.n) (pk : k ≤ p.n) (mk : mid ≤ k)
      (deep : right - mid + 2 * κ < i) (near : D.d (q.v i) (p.v k) ≤ κ) :=
    tracked_turn_point_occurs_after_contact p q κ qi sv pk sRange.2.le mk deep nearS near
  have uRead := report lv uv mu (show right - mid + 2 * κ < l by dsimp [l]; omega) nearU
  have vRead := report rr vv mv (show right - mid + 2 * κ < r by dsimp [l,r]; omega) nearV
  have tRead := report le_rfl tv mt (show right - mid + 2 * κ < q.n by dsimp [l,r] at long; omega) nearT
  refine ⟨s,u,v,t,tv,ms,?_,?_,?_,?_,⟨q.v 0,within 0 (Nat.zero_le _),?_⟩,
    ⟨q.v q.n,within q.n le_rfl,?_⟩,nearU,nearV⟩
  · dsimp [l] at uRead; omega
  · dsimp [r] at vRead; omega
  · omega
  · omega
  · rwa [D.symm]
  · rwa [D.symm]

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.padded_first_turn_window
