import WNGraphAlternatingStrips

/-! The alternating regions between two interlaced sequences of open
shores are separated by portions of their original boundaries. -/

namespace WellNestedWordProblem.GraphEnds

open Set

variable {X : Type} [TopologicalSpace X] (S : ℤ → Set X)

/-- Take the open strips between two consecutive shores, starting at
indices of the specified parity. -/
def alternatingOpenRegion (r : ℤ) : Set X :=
  {x | ∃ n : ℤ, x ∈ S (2 * n + r) ∧ x ∉ closure (S (2 * n + r + 1))}

/-- The part of a shore boundary between the preceding and following
shores, including contacts with either of those boundaries. -/
def clippedShoreBoundary (i : ℤ) : Set X :=
  (closure (S i) \ S i) ∩ (closure (S (i - 1)) \ S (i + 1))

theorem isOpen_alternatingOpenRegion (hopen : ∀ i, IsOpen (S i)) (r : ℤ) :
    IsOpen (alternatingOpenRegion S r) := by
  have eq : alternatingOpenRegion S r = ⋃ n : ℤ, S (2 * n + r) \ closure (S (2 * n + r + 1)) := by
    ext x
    rw [mem_iUnion]
    rfl
  rw [eq]
  exact isOpen_iUnion fun n => (hopen (2 * n + r)).sdiff isClosed_closure

theorem disjoint_alternatingOpenRegions
    (last : ∀ x, ∃ e o : ℤ,
      (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o)) :
    Disjoint (alternatingOpenRegion S 0) (alternatingOpenRegion S 1) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨j, hj, hoj⟩ ⟨k, hk, hek⟩
  obtain ⟨e, o, even, odd⟩ := last x
  have beforeE : j ≤ e := (even j).mp (by simpa only [add_zero] using hj)
  have beforeO : k ≤ o := (odd k).mp hk
  have afterO : o < j := lt_of_not_ge fun h => hoj (subset_closure (by
    simpa only [add_zero] using (odd j).mpr h))
  have afterE : e < k + 1 := lt_of_not_ge fun h => hek (subset_closure (by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact (even (k + 1)).mpr h))
  omega

set_option maxHeartbeats 800000 in
/-- The clipped boundaries account for all points outside the two
alternating open regions, including simultaneous boundary contacts. -/
theorem compl_union_alternatingOpenRegion_eq
    (last : ∀ x, ∃ e o : ℤ,
      (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o)) :
    (alternatingOpenRegion S 0 ∪ alternatingOpenRegion S 1)ᶜ = ⋃ i : ℤ, clippedShoreBoundary S i := by
  have evenAnti : Antitone (fun n : ℤ => S (2 * n)) := by
    intro i j le x hx
    obtain ⟨e, _, ends, _⟩ := last x
    exact (ends i).mpr (le.trans ((ends j).mp hx))
  have oddAnti : Antitone (fun n : ℤ => S (2 * n + 1)) := by
    intro i j le x hx
    obtain ⟨_, o, _, ends⟩ := last x
    exact (ends i).mpr (le.trans ((ends j).mp hx))
  ext x
  obtain ⟨e, o, even, odd⟩ := last x
  constructor
  · intro outside
    have noLeft : x ∉ alternatingOpenRegion S 0 := fun h => outside (Or.inl h)
    have noRight : x ∉ alternatingOpenRegion S 1 := fun h => outside (Or.inr h)
    by_cases order : o < e
    · have prev : x ∈ S (2 * e) := (even e).mpr le_rfl
      have atBoundary : x ∈ closure (S (2 * e + 1)) := by
        by_contra off
        exact noLeft ⟨e, by simpa only [add_zero] using prev, by simpa only [add_zero] using off⟩
      apply mem_iUnion.mpr
      refine ⟨2 * e + 1, ⟨atBoundary, fun h => order.not_ge ((odd e).mp h)⟩, ?_, ?_⟩
      · rw [add_sub_cancel_right]
        exact subset_closure prev
      · rw [show 2 * e + 1 + 1 = 2 * (e + 1) by omega, even]
        omega
    · have prev : x ∈ S (2 * o + 1) := (odd o).mpr le_rfl
      have atBoundary : x ∈ closure (S (2 * (o + 1))) := by
        by_contra off
        exact noRight ⟨o, prev, by rwa [show 2 * o + 1 + 1 = 2 * (o + 1) by omega]⟩
      apply mem_iUnion.mpr
      refine ⟨2 * (o + 1), ⟨atBoundary, ?_⟩, ?_, ?_⟩
      · rw [even]
        omega
      · rw [show 2 * (o + 1) - 1 = 2 * o + 1 by omega]
        exact subset_closure prev
      · rw [odd]
        omega
  · intro w
    obtain ⟨i, hi⟩ := mem_iUnion.mp w
    rcases hi with ⟨⟨hclosed, hoff⟩, hprev, hnext⟩
    have parity : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
    let n := i / 2
    have absent (r j : ℤ) {n : ℤ}
        (hle : j ≤ n) (mode : r = 0 ∨ r = 1)
        (prior : x ∈ closure (S (2 * n + r))) : x ∈ closure (S (2 * j + r)) := by
      rcases mode with rfl | rfl
      · simpa only [add_zero] using closure_mono (evenAnti hle) (by simpa only [add_zero] using prior)
      · exact closure_mono (oddAnti hle) prior
    intro hit
    rcases parity with h | h
    · have eq : i = 2 * n := h
      have prevIndex : i - 1 = 2 * (n - 1) + 1 := by omega
      rw [prevIndex] at hprev
      rw [eq] at hclosed hoff hnext
      rcases hit with ⟨j, hj, notFollowing⟩ | ⟨j, hj, notFollowing⟩
      · have before : j < n := by
          rw [even] at hoff
          simp only [add_zero, even] at hj
          omega
        exact notFollowing (by simpa only [add_zero] using absent 1 j (by omega : j ≤ n - 1) (Or.inr rfl) hprev)
      · have before : j < n := by
          rw [odd] at hnext hj
          omega
        have atE := absent 0 (j + 1) (by omega : j + 1 ≤ n) (Or.inl rfl) (by simpa only [add_zero] using hclosed)
        exact notFollowing (by simpa only [add_zero, show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using atE)
    · have eq : i = 2 * n + 1 := h
      have prevIndex : i - 1 = 2 * n := by omega
      have nextIndex : i + 1 = 2 * (n + 1) := by omega
      rw [prevIndex] at hprev
      rw [nextIndex] at hnext
      rw [eq] at hclosed hoff
      rcases hit with ⟨j, hj, notFollowing⟩ | ⟨j, hj, notFollowing⟩
      · have before : j ≤ n := by
          rw [even] at hnext
          simp only [add_zero, even] at hj
          omega
        exact notFollowing (by simpa only [add_zero] using absent 1 j before (Or.inr rfl) hclosed)
      · have before : j < n := by
          rw [odd] at hoff hj
          omega
        have atE := absent 0 (j + 1) (by omega : j + 1 ≤ n) (Or.inl rfl) (by simpa only [add_zero] using hprev)
        exact notFollowing (by simpa only [add_zero, show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using atE)

private theorem mem_closure_move (f : X ≃ₜ X) {k : ℤ}
    (shift : ∀ i x, f x ∈ S (i + k) ↔ x ∈ S i) (i : ℤ) (x : X) :
    f x ∈ closure (S (i + k)) ↔ x ∈ closure (S i) := by
  have eq : f '' S i = S (i + k) := by
    ext y
    obtain ⟨z, rfl⟩ := f.surjective y
    rw [f.injective.mem_set_image, shift]
  rw [← eq, ← f.image_closure, f.injective.mem_set_image]

/-- Moving forward one step exchanges the two alternating open regions. -/
theorem alternatingOpenRegion_move_one (f : X ≃ₜ X)
    (shift : ∀ i x, f x ∈ S (i + 1) ↔ x ∈ S i) (x : X) :
    (f x ∈ alternatingOpenRegion S 1 ↔ x ∈ alternatingOpenRegion S 0) ∧
    (f x ∈ alternatingOpenRegion S 0 ↔ x ∈ alternatingOpenRegion S 1) := by
  let closedShift (i : ℤ) := mem_closure_move S f shift i x
  constructor
  · constructor
    · rintro ⟨n, inside, outside⟩
      exact ⟨n, by simpa only [add_zero] using (shift (2 * n) x).mp inside,
        by simpa only [add_zero] using fun h => outside ((closedShift (2 * n + 1)).mpr h)⟩
    · rintro ⟨n, inside, outside⟩
      simp only [add_zero] at inside outside
      exact ⟨n, (shift (2 * n) x).mpr inside, fun h => outside ((closedShift (2 * n + 1)).mp h)⟩
  · constructor
    · rintro ⟨n, inside, outside⟩
      have inIndex : 2 * n + 0 = 2 * (n - 1) + 1 + 1 := by omega
      have outIndex : 2 * n + 0 + 1 = (2 * (n - 1) + 1 + 1) + 1 := by omega
      exact ⟨n - 1, (shift _ x).mp (inIndex ▸ inside), fun h => outside (outIndex.symm ▸ ((closedShift _).mpr h))⟩
    · rintro ⟨n, inside, outside⟩
      have inIndex : 2 * (n + 1) + 0 = 2 * n + 1 + 1 := by omega
      have outIndex : 2 * (n + 1) + 0 + 1 = (2 * n + 1 + 1) + 1 := by omega
      exact ⟨n + 1, inIndex.symm ▸ (shift _ x).mpr inside, fun h => outside ((closedShift _).mp (outIndex ▸ h))⟩

/-- An even step preserves each of the two alternating regions. -/
theorem alternatingOpenRegion_move_even (f : X ≃ₜ X) (k r : ℤ)
    (shift : ∀ i x, f x ∈ S (i + 2 * k) ↔ x ∈ S i) (x : X) :
    f x ∈ alternatingOpenRegion S r ↔ x ∈ alternatingOpenRegion S r := by
  have move (n : ℤ) : (f x ∈ S (2 * (n + k) + r) ∧ f x ∉ closure (S (2 * (n + k) + r + 1))) ↔
      (x ∈ S (2 * n + r) ∧ x ∉ closure (S (2 * n + r + 1))) := by
    rw [show 2 * (n + k) + r = (2 * n + r) + 2 * k by omega,
      show (2 * n + r) + 2 * k + 1 = (2 * n + r + 1) + 2 * k by omega,
      shift, mem_closure_move S f shift]
  constructor
  · rintro ⟨n, inside, outside⟩
    have eq : n - k + k = n := sub_add_cancel n k
    refine ⟨n - k, (move (n - k)).mp ?_⟩
    rw [eq]
    exact ⟨inside, outside⟩
  · rintro ⟨n, inside, outside⟩
    exact ⟨n + k, (move n).mpr ⟨inside, outside⟩⟩

theorem clippedShoreBoundary_move (f : X ≃ₜ X) {k : ℤ}
    (shift : ∀ i x, f x ∈ S (i + k) ↔ x ∈ S i) (i : ℤ) (x : X) :
    f x ∈ clippedShoreBoundary S (i + k) ↔ x ∈ clippedShoreBoundary S i := by
  change (f x ∈ closure (S (i + k)) ∧ f x ∉ S (i + k)) ∧
    (f x ∈ closure (S (i + k - 1)) ∧ f x ∉ S (i + k + 1)) ↔ _
  rw [show i + k - 1 = (i - 1) + k by omega, show i + k + 1 = (i + 1) + k by omega,
    mem_closure_move S f shift, shift, mem_closure_move S f shift, shift]
  rfl

set_option maxHeartbeats 900000 in
/-- At the meeting of two consecutive boundaries, the alternating
partition has the local geometry of the corner of those two shores. -/
theorem exists_local_corner_of_alternatingOpenRegions
    (hopen : ∀ i, IsOpen (S i)) (nested : ∀ i, closure (S (i + 2)) ⊆ S i)
    (last : ∀ x, ∃ e o : ℤ,
      (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    {x : X} (atZero : x ∈ closure (S 0) \ S 0) (atOne : x ∈ closure (S 1) \ S 1) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N,
      (y ∈ alternatingOpenRegion S 0 ↔ y ∈ S 0 \ closure (S 1)) ∧
      (y ∈ alternatingOpenRegion S 1 ↔ y ∈ S 1 ∪ (closure (S 0))ᶜ) := by
  let N := (S (-2) ∩ S (-1)) \ (closure (S 2) ∪ closure (S 3))
  have inN : x ∈ N := by
    refine ⟨⟨nested (-2) atZero.1, nested (-1) atOne.1⟩, fun h => ?_⟩
    exact h.elim (fun h => atZero.2 (nested 0 h)) (fun h => atOne.2 (nested 1 h))
  refine ⟨N, ((hopen (-2)).inter (hopen (-1))).sdiff (isClosed_closure.union isClosed_closure), inN, ?_⟩
  intro y hy
  obtain ⟨e, o, even, odd⟩ := last y
  have prevE : -1 ≤ e := (even (-1)).mp hy.1.1
  have prevO : -1 ≤ o := (odd (-1)).mp hy.1.2
  have nextE : e ≤ 0 := le_of_not_gt fun h =>
    hy.2 (Or.inl (subset_closure ((even 1).mpr h)))
  have nextO : o ≤ 0 := le_of_not_gt fun h =>
    hy.2 (Or.inr (subset_closure ((odd 1).mpr h)))
  constructor
  · constructor
    · rintro ⟨n, inside, outside⟩
      simp only [add_zero] at inside outside
      have before := (even n).mp inside
      have after : o < n := lt_of_not_ge fun h => outside (subset_closure ((odd n).mpr h))
      have zero : n = 0 := by omega
      subst n
      exact ⟨inside, outside⟩
    · rintro ⟨inside, outside⟩
      exact ⟨0, inside, outside⟩
  · constructor
    · rintro ⟨n, inside, outside⟩
      have before := (odd n).mp inside
      have after : e < n + 1 := lt_of_not_ge fun h => outside (subset_closure (by
        rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
        exact (even (n + 1)).mpr h))
      rcases (show n = -1 ∨ n = 0 by omega) with rfl | rfl
      · exact Or.inr outside
      · exact Or.inl inside
    · rintro (inside | outside)
      · exact ⟨0, inside, fun h => hy.2 (Or.inl h)⟩
      · refine ⟨-1, ?_, ?_⟩
        · simpa only [show 2 * (-1 : ℤ) + 1 = -1 by decide] using hy.1.2
        · simpa only [show 2 * (-1 : ℤ) + 1 + 1 = 0 by decide, mem_compl_iff] using outside

/-- When two consecutive boundaries meet, both clipped pieces contain
the meeting point. -/
theorem mem_consecutive_clipped_boundaries
    (nested : ∀ i, closure (S (i + 2)) ⊆ S i)
    {x : X} (i : ℤ) (here : x ∈ closure (S i) \ S i)
    (next : x ∈ closure (S (i + 1)) \ S (i + 1)) :
    x ∈ clippedShoreBoundary S i ∩ clippedShoreBoundary S (i + 1) := by
  have before : x ∈ S (i - 1) := nested (i - 1) (by
    rw [show i - 1 + 2 = i + 1 by omega]
    exact next.1)
  have later : x ∉ S (i + 1 + 1) := fun h =>
    here.2 (nested i (by rw [show i + 2 = i + 1 + 1 by omega]; exact subset_closure h))
  exact ⟨⟨here, subset_closure before, next.2⟩, ⟨next, by rw [add_sub_cancel_right]; exact here.1, later⟩⟩

end WellNestedWordProblem.GraphEnds
