import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# A cut in an actual derivation

Positions and times start at zero. All position intervals are half open.
The proof uses blocks longer than the number of letters added by a step.
This guarantees a mixed stage in each leaf, even if different blocks start
or finish at the same time. Taking medians does not require distinct times.
-/

namespace Edt0lWordProblem

/-- A growing set of positions in a word of length `N`. The marked boundaries
may include redundant cuts, for example the positions of empty components. -/
structure Sweep (N D r : ℕ) where
  Seen : ℕ → ℕ → Prop
  empty : ∀ p, p < N → ¬ Seen 0 p
  full : ∃ t, ∀ p, p < N → Seen t p
  mono : ∀ {s t p}, s ≤ t → Seen s p → Seen t p
  step : ∀ t a, a + D < N → ¬ ∀ p, a ≤ p → p ≤ a + D → ¬ Seen t p ∧ Seen (t+1) p
  cuts : ℕ → Finset ℕ
  bound : ∀ t, (cuts t).card ≤ r
  flat : ∀ t a b, b ≤ N → (∀ z ∈ cuts t, z ≤ a ∨ b ≤ z) →
    ∀ p q, a ≤ p → p < b → a ≤ q → q < b → (Seen t p ↔ Seen t q)

/-- A nested ternary family of pairs of blocks of length `n`, where
`pair a b` names the two blocks [a,a+n) and [b-n,b). -/
inductive Nested (pair : ℕ → ℕ → Prop) (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | leaf (a b : ℕ) (len : a + n + n = b) (root : pair a b) : Nested pair n 0 a b
  | node {h a b c d : ℕ} (root : pair a b)
      (left : Nested pair n h (a+n) c) (middle : Nested pair n h c d)
      (right : Nested pair n h d (b-n)) : Nested pair n (h+1) a b

theorem Nested.length_le {pair : ℕ → ℕ → Prop} {n h a b : ℕ}
    (w : Nested pair n h a b) (hn : 0 < n) : a + n + n ≤ b := by
  induction w <;> omega

namespace Sweep

variable {N D r n h a b : ℕ} (s : Sweep N D r)

/-- At time `t` precisely one of the two blocks is fully present,
and the other has no letters present. -/
def Separated (t n a b : ℕ) : Prop :=
  ∀ p q, a ≤ p → p < a+n → b-n ≤ q → q < b → (s.Seen t p ↔ ¬ s.Seen t q)

private def inside (t a b : ℕ) : Finset ℕ :=
  (s.cuts t).filter fun z => a < z ∧ z < b

private structure Witness (h a b t : ℕ) : Prop where
  yes : ∃ p, a ≤ p ∧ p < b ∧ s.Seen t p
  no : ∃ q, a ≤ q ∧ q < b ∧ ¬ s.Seen t q
  many : h < (s.inside t a b).card

private theorem mixed (hn : D < n) (ha : a+n ≤ b) (hb : b ≤ N) :
    ∃ t, s.Witness 0 a b t := by
  classical
  have ex : ∃ t, ∃ p, a ≤ p ∧ p < b ∧ s.Seen t p := by
    obtain ⟨t, ht⟩ := s.full
    exact ⟨t, a, le_rfl, by omega, ht _ (by omega)⟩
  have first := Nat.find_spec ex
  have early := fun {m} => Nat.find_min ex (m := m)
  generalize Nat.find ex = t at first early
  cases t with
  | zero =>
    obtain ⟨p, _, hp, seen⟩ := first
    exact (s.empty p (by omega) seen).elim
  | succ t =>
    have hole : ∃ q, a ≤ q ∧ q < b ∧ ¬ s.Seen (t+1) q := by
      by_contra missing
      apply s.step t a (by omega)
      intro p hp hq
      exact ⟨fun h => early (Nat.lt_succ_self _) ⟨p, hp, by omega, h⟩,
        by by_contra h; exact missing ⟨p, hp, by omega, h⟩⟩
    refine ⟨t+1, first, hole, ?_⟩
    obtain ⟨p, hp, hp', yes⟩ := first
    obtain ⟨q, hq, hq', no⟩ := hole
    by_contra h
    have eq : s.inside (t+1) a b = ∅ := Finset.card_eq_zero.mp (by omega)
    apply no
    apply (s.flat (t+1) a b hb _ p q hp hp' hq hq').mp yes
    intro z hz
    by_contra bad
    have hz' : z ∈ s.inside (t+1) a b := Finset.mem_filter.mpr ⟨hz, by omega⟩
    simp [eq] at hz'

private theorem lift {i j t : ℕ}
    (hn : D < n) (hi : a+n ≤ i) (hj : j ≤ b-n) (hb : b ≤ N)
    (w : s.Witness h i j t)
    (yes : ∃ p, a ≤ p ∧ p < b ∧ (p < i ∨ j ≤ p) ∧ s.Seen t p)
    (no : ∃ p, a ≤ p ∧ p < b ∧ (p < i ∨ j ≤ p) ∧ ¬ s.Seen t p)
    (keep : ¬ s.Separated t n a b) : s.Witness (h+1) a b t := by
  obtain ⟨p, hp, hp', op, yp⟩ := yes
  obtain ⟨q, hq, hq', oq, nq⟩ := no
  obtain ⟨u, hu, hu', _⟩ := w.yes
  refine ⟨⟨p,hp,hp',yp⟩, ⟨q,hq,hq',nq⟩, ?_⟩
  have sub : s.inside t i j ⊆ s.inside t a b := by
    intro z hz
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz, by omega⟩
  by_contra bad
  have same := Finset.eq_of_subset_of_card_le sub (by have := w.many; omega)
  have cut : ∀ z ∈ s.cuts t, a < z → z < b → i < z ∧ z < j := by
    intro z hz h₁ h₂
    have mem : z ∈ s.inside t a b := Finset.mem_filter.mpr ⟨hz,h₁,h₂⟩
    rw [← same] at mem
    exact (Finset.mem_filter.mp mem).2
  have l := s.flat t a i (by omega) (by
    intro z hz
    by_contra bad'
    have := cut z hz (by omega) (by omega)
    omega)
  have rgt := s.flat t j b hb (by
    intro z hz
    by_contra bad'
    have := cut z hz (by omega) (by omega)
    omega)
  apply keep
  intro x y hx hx' hy hy'
  have ne : ∀ {z}, a ≤ z → z < b → (z < i ∨ j ≤ z) →
      (s.Seen t z ↔ s.Seen t x) ∨ (s.Seen t z ↔ s.Seen t y) := by
    rintro z hz hz' (hl|hr)
    · exact Or.inl (l z x hz hl hx (by omega))
    · exact Or.inr (rgt z y hr hz' (by omega) hy')
  have ep := ne hp hp' op
  have eq := ne hq hq' oq
  grind

private theorem median {i j x y z v t u w : ℕ}
    (hn : D < n) (hi : a+n ≤ i) (hj : j ≤ b-n) (hb : b ≤ N)
    (hx : a ≤ x) (hy : y ≤ b) (hz : a ≤ z) (hv : v ≤ b)
    (ox : y ≤ i ∨ j ≤ x) (oz : v ≤ i ∨ j ≤ z)
    (ww : s.Witness h i j t) (wu : s.Witness h x y u) (wv : s.Witness h z v w)
    (hu : u ≤ t) (hw : t ≤ w) (keep : ¬ s.Separated t n a b) :
    ∃ t, s.Witness (h+1) a b t := by
  obtain ⟨p, hp, hp', yp⟩ := wu.yes
  obtain ⟨q, hq, hq', nq⟩ := wv.no
  exact ⟨t, s.lift hn hi hj hb ww
    ⟨p, by omega, by omega, by omega, s.mono hu yp⟩
    ⟨q, by omega, by omega, by omega, fun e => nq (s.mono hw e)⟩ keep⟩

private theorem wide {pair : ℕ → ℕ → Prop} (hn : D < n) (hb : b ≤ N)
    (tree : Nested pair n h a b) (keep : ∀ a b, pair a b → ∀ t, ¬ s.Separated t n a b) :
    ∃ t, s.Witness h a b t := by
  induction tree with
  | leaf a b len _ => exact s.mixed hn (by omega) hb
  | @node h a b c d root l m rg il im ir =>
    have hl := l.length_le (by omega)
    have hm := m.length_le (by omega)
    have hr := rg.length_le (by omega)
    obtain ⟨x, wx⟩ := il (by omega)
    obtain ⟨y, wy⟩ := im (by omega)
    obtain ⟨z, wz⟩ := ir (by omega)
    have orders : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) ∨ (y ≤ x ∧ x ≤ z) ∨
        (z ≤ x ∧ x ≤ y) ∨ (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x) := by omega
    rcases orders with (⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩)
    · apply s.median hn _ _ hb _ _ _ _ _ _ wy wx wz e f (keep _ _ root _ ) <;> omega
    · apply s.median hn _ _ hb _ _ _ _ _ _ wy wz wx e f (keep _ _ root _ ) <;> omega
    · apply s.median hn _ _ hb _ _ _ _ _ _ wx wy wz e f (keep _ _ root _ ) <;> omega
    · apply s.median hn _ _ hb _ _ _ _ _ _ wx wz wy e f (keep _ _ root _ ) <;> omega
    · apply s.median hn _ _ hb _ _ _ _ _ _ wz wx wy e f (keep _ _ root _ ) <;> omega
    · apply s.median hn _ _ hb _ _ _ _ _ _ wz wy wx e f (keep _ _ root _ ) <;> omega

/-- A genuine stage of the sweep separates a corresponding pair of blocks. -/
theorem exists_separated {pair : ℕ → ℕ → Prop} (hn : D < n)
    (tree : Nested pair n r 0 N) :
    ∃ a b, pair a b ∧ ∃ t, s.Separated t n a b := by
  classical
  by_contra bad
  obtain ⟨t,w⟩ := s.wide hn le_rfl tree (fun a b h t ht => bad ⟨a,b,h,t,ht⟩)
  exact (Nat.not_lt.mpr ((Finset.card_filter_le _ _).trans (s.bound t))) w.many

end Sweep
end Edt0lWordProblem
