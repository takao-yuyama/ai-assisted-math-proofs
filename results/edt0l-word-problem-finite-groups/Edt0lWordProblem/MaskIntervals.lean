import Edt0lWordProblem.Mask
import Edt0lWordProblem.Reveal
import Mathlib.Data.Finset.Max

/-!
# Disjoint intervals for exposed positions
-/
namespace Edt0lWordProblem.Sweep

variable {N D r : ℕ} (s : Sweep N D r)

open Classical in
noncomputable def positions (t : ℕ) := (Finset.range N).filter (s.Seen t)

@[simp] theorem mem_positions {p t : ℕ} : p ∈ s.positions t ↔ p < N ∧ s.Seen t p := by
  simp [positions]

theorem positions_mono : Monotone s.positions := by
  intro t u e p hp
  rw [mem_positions] at hp ⊢
  exact ⟨hp.1, s.mono e hp.2⟩

theorem positions_full : ∃ t, s.positions t = Finset.range N := by
  obtain ⟨t,h⟩ := s.full
  refine ⟨t, ?_⟩
  ext p
  simp
  exact h p

private theorem suffix (t a k : ℕ) (ha : a ≤ N)
    (hk : ((s.cuts t).filter fun z => a < z ∧ z < N).card ≤ k) :
    ∃ v : List (ℕ × ℕ), v.length ≤ k+1 ∧
      (∀ e ∈ v, a ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ N) ∧ v.Pairwise (fun e f => e.2 ≤ f.1) ∧
      ∀ p, (a ≤ p ∧ p ∈ s.positions t) ↔ ∃ e ∈ v, e.1 ≤ p ∧ p < e.2 := by
  classical
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    let S := (s.cuts t).filter fun z => a < z ∧ z < N
    have block : ∀ b, a ≤ b → b ≤ N → (∀ z ∈ s.cuts t, z ≤ a ∨ b ≤ z) →
        ∀ p, a ≤ p → p < b → (p ∈ s.positions t ↔ s.Seen t a) := by
      intro b ab bn flat p hp hp'
      rw [mem_positions, and_iff_right (by omega : p < N)]
      exact s.flat t a b bn flat p a hp hp' le_rfl (by omega)
    by_cases ex : S.Nonempty
    · let b := S.min' ex
      have hb : b ∈ S := S.min'_mem ex
      obtain ⟨_,hab,bn⟩ := Finset.mem_filter.mp hb
      have next : ((s.cuts t).filter fun z => b < z ∧ z < N).card < k := by
        apply lt_of_lt_of_le _ hk
        apply Finset.card_lt_card
        refine ⟨?_,fun e => ?_⟩
        · intro z hz
          obtain ⟨hz,lo,hi⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz,by omega,hi⟩
        · exact (Nat.lt_irrefl b) (Finset.mem_filter.mp (e hb)).2.1
      obtain ⟨v,len,bd,pair,eq⟩ := ih _ next b bn.le le_rfl
      have here := block b hab.le bn.le (by
        intro z hz
        by_contra bad
        have := S.min'_le z (Finset.mem_filter.mpr ⟨hz,by omega⟩)
        change b ≤ z at this
        omega)
      by_cases on : s.Seen t a
      · refine ⟨(a,b)::v,by simp; omega,?_,?_,?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl|he
          · exact ⟨le_rfl,hab.le,bn.le⟩
          exact ⟨hab.le.trans (bd _ he).1,(bd _ he).2⟩
        · exact List.pairwise_cons.mpr ⟨fun e he => (bd _ he).1, pair⟩
        · intro p
          simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← eq]
          by_cases h : a ≤ p ∧ p < b
          · exact iff_of_true ⟨h.1,(here p h.1 h.2).mpr on⟩ (.inl h)
          · grind
      · refine ⟨v,by omega,fun e he => ⟨hab.le.trans (bd _ he).1,(bd _ he).2⟩,pair,?_⟩
        intro p
        rw [← eq]
        exact ⟨fun ⟨hp,hp'⟩ => ⟨le_of_not_gt (fun e => on ((here p hp e).mp hp')),hp'⟩,
          fun ⟨hp,hp'⟩ => ⟨hab.le.trans hp,hp'⟩⟩
    · have here := block N ha le_rfl (by
        intro z hz
        by_contra bad
        exact ex ⟨z,Finset.mem_filter.mpr ⟨hz,by omega⟩⟩)
      by_cases on : s.Seen t a
      · refine ⟨[(a,N)],by simp,by simp [ha],by simp,?_⟩
        intro p
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun ⟨hp,hp'⟩ => ⟨hp,(s.mem_positions.mp hp').1⟩,
          fun ⟨hp,hp'⟩ => ⟨hp,(here p hp hp').mpr on⟩⟩
      · refine ⟨[],by simp,by simp,by simp,?_⟩
        intro p
        simp only [List.not_mem_nil, false_and, exists_false, iff_false]
        exact fun ⟨hp,hp'⟩ => on ((here p hp (s.mem_positions.mp hp').1).mp hp')

theorem exists_intervals_positions (t : ℕ) :
    ∃ v : List (ℕ × ℕ), v.length ≤ r+1 ∧
      (∀ e ∈ v, e.1 ≤ e.2 ∧ e.2 ≤ N) ∧ v.Pairwise (fun e f => e.2 ≤ f.1) ∧
      ∀ p, p ∈ s.positions t ↔ ∃ e ∈ v, e.1 ≤ p ∧ p < e.2 := by
  simpa using s.suffix t 0 r (Nat.zero_le _) ((Finset.card_filter_le _ _).trans (s.bound t))

end Edt0lWordProblem.Sweep
