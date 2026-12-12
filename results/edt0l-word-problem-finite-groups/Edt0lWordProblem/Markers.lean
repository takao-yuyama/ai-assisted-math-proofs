import Edt0lWordProblem.Erase
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Nodup

/-! Inserting gaps of distinct lengths between letters prevents repetition of any
factor that contains two or more retained letters. -/

namespace Edt0lWordProblem

private def mark (n : ℕ) : List Y → List (Option Y)
  | [] => []
  | a :: w => some a :: List.replicate n none ++ mark (n + 1) w

private theorem erase_mark (w : List Y) (n : ℕ) : erase (mark n w) = w := by
  have h (k : ℕ) : erase (List.replicate k (none : Option Y)) = [] := by
    induction k <;> simp [List.replicate_succ, *]
  induction w generalizing n <;> simp [mark, *]

/-- Count the gaps between retained letters. The state is absent before the first
retained letter and otherwise records the length of the current run of markers. -/
private def gaps (s : Option ℕ) : List (Option Y) → List ℕ × Option ℕ
  | [] => ([], s)
  | none :: w => gaps (s.map Nat.succ) w
  | some _ :: w =>
    let (r, t) := gaps (some 0) w
    (s.toList ++ r, t)

private theorem gaps_append (s : Option ℕ) (x y : List (Option Y)) :
    gaps s (x ++ y) = ((gaps s x).1 ++ (gaps (gaps s x).2 y).1, (gaps (gaps s x).2 y).2) := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih =>
    cases a with
    | none => exact ih _
    | some a => simp [gaps, ih, List.append_assoc]

private theorem gaps_from_none_sublist (s : Option ℕ) (x : List (Option Y)) :
    List.Sublist (gaps none x).1 (gaps s x).1 := by
  induction x generalizing s with
  | nil => exact List.Sublist.slnil
  | cons a x ih =>
    cases a with
    | none => exact ih _
    | some a =>
      simp only [gaps, Option.toList_none, List.nil_append]
      exact List.sublist_append_right _ _

private theorem gaps_flatMap_sublist (s : Option ℕ) (ls : List L) (F : L → List (Option Y)) :
    List.Sublist (ls.flatMap fun a => (gaps none (F a)).1) (gaps s (ls.flatMap F)).1 := by
  induction ls generalizing s with
  | nil => exact List.Sublist.slnil
  | cons a ls ih =>
    simp only [List.flatMap_cons, gaps_append]
    exact (gaps_from_none_sublist s (F a)).append (ih _)

private theorem gaps_replicate (k n : ℕ) :
    gaps (some k) (List.replicate n (none : Option Y)) = ([], some (k + n)) := by
  induction n generalizing k with
  | zero => simp [gaps]
  | succ n ih =>
    simp only [List.replicate_succ, gaps, Option.map_some, ih]
    congr 2
    omega

private theorem gaps_mark_cons (a : Y) (w : List Y) (n : ℕ) (s : Option ℕ) :
    (gaps s (mark n (a :: w))).1 = s.toList ++ List.range' n w.length := by
  induction w generalizing a n s with
  | nil => simp [mark, gaps, gaps_replicate]
  | cons b w ih =>
    change s.toList ++ (gaps (some 0) (List.replicate n none ++ mark (n + 1) (b :: w))).1 = _
    rw [gaps_append, gaps_replicate]
    simp only [List.nil_append, Nat.zero_add, ih, Option.toList_some, List.length_cons,
      List.range'_succ, List.cons_append]

private theorem gaps_length (s : Option ℕ) (w : List (Option Y)) :
    (gaps s w).1.length = ((erase w).length + s.toList.length) - 1 := by
  induction w generalizing s with
  | nil => cases s <;> simp [gaps]
  | cons a w ih =>
    cases a with
    | none => cases s <;> simp [gaps, ih]
    | some a =>
      simp [gaps, ih, Nat.add_comm, Nat.add_assoc]
      omega

private theorem nodup_filter_of_gaps (ls : List L) (F : L → List (Option Y))
    (h : (ls.flatMap fun a => (gaps none (F a)).1).Nodup) :
    (ls.filter fun a => 1 < (erase (F a)).length).Nodup := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    obtain ⟨_, ht, hdisj⟩ := List.nodup_append.mp h
    have hnt := ih ht
    by_cases hp : 1 < (erase (F a)).length
    · simp only [List.filter_cons, decide_eq_true hp, ite_true, List.nodup_cons]
      refine ⟨fun ha => ?_, hnt⟩
      have hne : (gaps none (F a)).1 ≠ [] := by
        intro hz
        have hh := gaps_length none (F a)
        simp [hz] at hh
        omega
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
      exact hdisj k hk k (List.mem_flatMap.mpr ⟨a, (List.mem_filter.mp ha).1, hk⟩) rfl
    · simpa [hp] using hnt

/-- Mark each gap in a word so that identical factors which retain at least two
letters cannot occur in disjoint positions. -/
theorem exists_marked {Y : Type u} (w : List Y) :
    ∃ s : List (Option Y), erase s = w ∧
      ∀ (L : Type u) (ls : List L) (F : L → List (Option Y)), ls.flatMap F = s →
        (ls.filter fun a => 1 < (erase (F a)).length).Nodup := by
  refine ⟨mark 1 w, erase_mark w 1, fun L ls F hw => ?_⟩
  apply nodup_filter_of_gaps
  have h := gaps_flatMap_sublist none ls F
  rw [hw] at h
  apply h.nodup
  cases w with
  | nil => exact List.nodup_nil
  | cons a w => rw [gaps_mark_cons]; simp [List.nodup_range']

end Edt0lWordProblem
