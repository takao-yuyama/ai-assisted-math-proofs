import WellNestedWordProblem.MalnormalSpecialQuotients.TrackJoinedWallFirstTurn

/-! A horizontal bank met far inside the first collar cannot be
met again through a distinct bank of the same joined wall. The
first turn of such an itinerary would give a long interval in
the overlap of two different collar neighbourhoods. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V W T I : Type} {D : Distance V} {δ M κ H : ℕ}
variable (S : BankTurnGeometry D W T I δ M)

theorem BankTurnGeometry.first_turn_tracks_of_two_banks
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (track : CollarRouteTracking D δ M κ)
    (tall : ∀ {a b t},a ≠ b → S.attach a t → S.attach b t →
      ∀ x ∈ S.bank a ∩ S.turn t,∀ y ∈ S.turn t ∩ S.bank b,H ≤ D.d x y)
    (p : Arc D) {u v : ℕ} (uv : u ≤ p.n) (vv : v ≤ p.n)
    {first last : W} (same : S.SameWall first last) (different : first ≠ last)
    (start : p.v u ∈ S.bank first) (stop : p.v v ∈ S.bank last) :
    ∃ (t : T) (q : Arc D), S.attach first t ∧ q.first ∈ S.bank first ∧ H ≤ q.n ∧
      (∀ j ≤ q.n,q.v j ∈ S.turn t) ∧
      ∀ j ≤ q.n,∃ i ≤ p.n,D.d (q.v j) (p.v i) ≤ κ := by
  rcases Nat.le_total u v with forward|backward
  · obtain ⟨t,q,attach,first_,wide,inside,close⟩ :=
      S.first_turn_track_between_two_banks hyp geo track @tall p forward vv same different start stop
    exact ⟨t,q,attach,first_,wide,inside,fun j hj=>by
      obtain ⟨i,_,iv,d⟩ := close j hj
      exact ⟨i,iv.trans vv,d⟩⟩
  · have order : p.n-u ≤ p.n-v := Nat.sub_le_sub_left backward p.n
    have source : p.rev.v (p.n-u)∈S.bank first := by
      simpa [TriangleCore.Arc.rev,Nat.sub_sub_self uv] using start
    have finish : p.rev.v (p.n-v)∈S.bank last := by
      simpa [TriangleCore.Arc.rev,Nat.sub_sub_self vv] using stop
    obtain ⟨t,q,attach,first_,wide,inside,close⟩ :=
      S.first_turn_track_between_two_banks hyp geo track @tall p.rev order (Nat.sub_le ..) same different source finish
    exact ⟨t,q,attach,first_,wide,inside,fun j hj=>by
      obtain ⟨i,_,_,d⟩ := close j hj
      exact ⟨p.n-i,Nat.sub_le ..,d⟩⟩

theorem BankTurnGeometry.no_second_bank_deep_in_horizontal_collar
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (track : CollarRouteTracking D δ M κ)
    (tall : ∀ {a b t},a ≠ b → S.attach a t → S.attach b t →
      ∀ x ∈ S.bank a ∩ S.turn t,∀ y ∈ S.turn t ∩ S.bank b,H ≤ D.d x y)
    (p : Arc D) (L : ℕ) (height : L+2*κ < H) (i : I)
    (gated : ∀ i,Gated D (S.baseCollar i))
    (overlap : ∀ j,j≠i → OverlapBound D (S.baseCollar i) (S.baseCollar j) (2*κ) L)
    {a b : W} (noHere : ∀ t,S.attach a t → S.collar t≠i)
    {left mid right bottom top k : ℕ}
    (paddedLeft : bottom+L ≤ left) (lm : left ≤ mid) (mr : mid ≤ right) (paddedRight : right+L ≤ top)
    (top_ : top ≤ p.n) (valid : k ≤ p.n)
    (onBank : p.v mid ∈ S.bank a) (atEnd : p.v k ∈ S.bank b)
    (awayL : p.v left ∉ Superconvex.neighborhood D (S.bank a) κ) (awayR : p.v right ∉ Superconvex.neighborhood D (S.bank a) κ)
    (nearL : p.v bottom ∈ Superconvex.neighborhood D (S.baseCollar i) κ)
    (nearR : p.v top ∈ Superconvex.neighborhood D (S.baseCollar i) κ)
    (same : S.SameWall a b) (different : a≠b) : False := by
  obtain ⟨t,q,attached,onFirst,length,inside,tracking⟩ :=
    S.first_turn_tracks_of_two_banks hyp geo track @tall p (by omega) valid same different onBank atEnd
  obtain ⟨s,sv,nearS⟩ := tracking 0 (Nat.zero_le _)
  obtain ⟨z,zv,nearZ⟩ := tracking q.n le_rfl
  have hits : p.v s ∈ Superconvex.neighborhood D (S.bank a) κ := ⟨q.first,onFirst,by rw [D.symm]; exact nearS⟩
  have inSecond {j u : ℕ} (qj : j ≤ q.n) (near : D.d (q.v j) (p.v u) ≤ κ) :
      p.v u ∈ Superconvex.neighborhood D (S.baseCollar (S.collar t)) κ :=
    ⟨q.v j,S.inside t (inside j qj),by rwa [D.symm]⟩
  have first := D.triangle (q.v 0) (p.v s) (q.v q.n)
  have second := D.triangle (p.v s) (p.v z) (q.v q.n)
  rw [D.symm (p.v z) (q.v q.n)] at second
  rw [q.iso 0 q.n (Nat.zero_le _) le_rfl,Nat.sub_zero] at first
  apply large_second_turn_cannot_start_deep_in_first_collar
      (gated i) (gated (S.collar t)) (S.bankGated a) p κ L (overlap (S.collar t) (noHere t attached))
      paddedLeft lm mr paddedRight top_ sv zv onBank awayL awayR hits nearL nearR
      (inSecond (Nat.zero_le _) nearS) (inSecond le_rfl nearZ)
  omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.no_second_bank_deep_in_horizontal_collar
