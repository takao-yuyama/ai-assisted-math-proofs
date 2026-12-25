import Mcflwn.Trees

/-! Bounds on factors of perfect trees and on the outputs of independent holes. -/
namespace Mcflwn

open Letter Block

def Periodic (d : ℕ) (w : Word) : Prop :=
  ∀ i, ∀ h : i+d < w.length, w[i] = w[i+d]

theorem Periodic.of_infix {d : ℕ} {u v : Word} (hp : Periodic d v) (h : u <:+: v) :
    Periodic d u := by
  obtain ⟨l, r, rfl⟩ := h
  intro i hi
  have h₁ : l.length + i + d < (l ++ u ++ r).length := by simp; omega
  have he := hp _ h₁
  simp only [List.getElem_append_left (as := l ++ u) (show l.length + i < (l ++ u).length by simp; omega),
    List.getElem_append_left (as := l ++ u) (show l.length + i + d < (l ++ u).length by simp; omega),
    List.getElem_append_right (as := l) (show l.length ≤ l.length + i by omega),
    List.getElem_append_right (as := l) (show l.length ≤ l.length + i + d by omega)] at he
  simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using he

theorem not_periodic_perfectWord {d : ℕ} (hd : 0 < d) : ¬ Periodic d (perfectWord d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  intro hp
  rw [perfectWord_succ] at hp
  have he := hp 0 (by simp [code, run]; omega)
  simp only [Nat.zero_add, code] at he
  have h : k+1 < (o :: run (k+1) ++ [b]).length := by simp [run]
  simp only [List.getElem_append_left (show 0 < (o :: run (k+1) ++ [b] ++ perfectWord k ++ perfectWord k).length by simp),
    List.getElem_append_left (show 0 < (o :: run (k+1) ++ [b] ++ perfectWord k).length by simp),
    List.getElem_append_left (show 0 < (o :: run (k+1) ++ [b]).length by simp),
    List.getElem_append_left (show k+1 < (o :: run (k+1) ++ [b] ++ perfectWord k ++ perfectWord k).length by simp [run]; omega),
    List.getElem_append_left (show k+1 < (o :: run (k+1) ++ [b] ++ perfectWord k).length by simp [run]; omega),
    List.getElem_append_left h] at he
  simp [run, List.getElem_append_left (show k < (List.replicate (k+1) a).length by simp)] at he

theorem perfectWord_infix_perfectWord {d n : ℕ} (h : d ≤ n) : perfectWord d <:+: perfectWord n := by
  induction h with
  | refl => exact List.infix_refl _
  | @step n _ ih =>
    rw [perfectWord_succ]
    exact ih.trans ⟨_, _, rfl⟩

theorem leaves_le_of_infix {u v : Word} (h : u <:+: v) : leaves u ≤ leaves v :=
  h.count_le e

private theorem prefix_of_prefix_append {u v s : Word} (hs : s <:+: u)
    {w : Word} (hw : w <+: u ++ v) (hn : ¬ s <:+: w) : w <+: u :=
  (List.prefix_or_prefix_of_prefix hw (List.prefix_append u v)).resolve_right
    (fun h => hn (hs.trans h.isInfix))

private theorem suffix_of_suffix_append {u v s : Word} (hs : s <:+: v)
    {w : Word} (hw : w <:+ u ++ v) (hn : ¬ s <:+: w) : w <:+ v :=
  (List.suffix_or_suffix_of_suffix hw (List.suffix_append u v)).resolve_right
    (fun h => hn (hs.trans h.isInfix))

private theorem extend_left {u v s : Word} (hu : leaves u = 0)
    {C : ℕ} (hv : ∀ w, w <:+: v → ¬ s <:+: w → leaves w ≤ C)
    (w : Word) (hw : w <:+: u ++ v) (hn : ¬ s <:+: w) : leaves w ≤ C := by
  rcases List.infix_append_iff.mp hw with h | h | ⟨x,y,rfl,hx,hy⟩
  · exact (leaves_le_of_infix h).trans (by omega)
  · exact hv _ h hn
  · rw [leaves_append]
    have := leaves_le_of_infix hx.isInfix
    have := hv y hy.isInfix (fun h => hn (h.trans (List.suffix_append x y).isInfix))
    omega

private theorem extend_right {u v s : Word} (hv : leaves v = 0)
    {C : ℕ} (hu : ∀ w, w <:+: u → ¬ s <:+: w → leaves w ≤ C)
    (w : Word) (hw : w <:+: u ++ v) (hn : ¬ s <:+: w) : leaves w ≤ C := by
  rcases List.infix_append_iff.mp hw with h | h | ⟨x,y,rfl,hx,hy⟩
  · exact hu _ h hn
  · exact (leaves_le_of_infix h).trans (by omega)
  · rw [leaves_append]
    have := leaves_le_of_infix hy.isInfix
    have := hu x hx.isInfix (fun h => hn (h.trans (List.prefix_append x y).isInfix))
    omega

/-- A factor missing the entire height-d tree can touch at most two consecutive
height-d subtrees. The two end bounds are used when the factor crosses a join. -/
theorem leaves_le_of_not_infix (d n : ℕ) :
    (∀ w, w <+: perfectWord n → ¬ perfectWord d <:+: w → leaves w ≤ 2^d) ∧
    (∀ w, w <:+ perfectWord n → ¬ perfectWord d <:+: w → leaves w ≤ 2^d) ∧
    (∀ w, w <:+: perfectWord n → ¬ perfectWord d <:+: w → leaves w ≤ 2^d + 2^d) := by
  induction n with
  | zero =>
    have h (w : Word) (hw : w <:+: perfectWord 0) : leaves w ≤ 2^d :=
      (leaves_le_of_infix hw).trans (by rw [leaves_perfectWord, Nat.pow_zero]; exact Nat.one_le_pow d 2 (by decide))
    exact ⟨fun w hw _ => h w hw.isInfix, fun w hw _ => h w hw.isInfix,
      fun w hw _ => (h w hw).trans (Nat.le_add_right ..)⟩
  | succ n ih =>
    by_cases hd : n+1 ≤ d
    · have h (w : Word) (hw : w <:+: perfectWord (n+1)) : leaves w ≤ 2^d :=
        (leaves_le_of_infix hw).trans (by rw [leaves_perfectWord]; exact Nat.pow_le_pow_right (by decide) hd)
      exact ⟨fun w hw _ => h w hw.isInfix, fun w hw _ => h w hw.isInfix,
        fun w hw _ => (h w hw).trans (Nat.le_add_right ..)⟩
    have hf := perfectWord_infix_perfectWord (show d ≤ n by omega)
    rw [perfectWord_succ, List.append_assoc (code _) (perfectWord n) (perfectWord n)]
    have ho : leaves (code (opening (n+1))) = 0 := by simp [leaves, code, run, List.count_replicate]
    have hc : leaves (code (closing (n+1))) = 0 := by simp [leaves, code, run, List.count_replicate]
    refine ⟨fun w hw hn => ?_, fun w hw hn => ?_, extend_right hc (extend_left ho ?_)⟩
    · have h := prefix_of_prefix_append (hf.trans (List.suffix_append (code _) (perfectWord n)).isInfix)
        (v := perfectWord n ++ code (closing (n+1))) (w := w)
        (by simpa [List.append_assoc] using hw) hn
      rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h' | h'
      · exact (leaves_le_of_infix h'.isInfix).trans (by simp [ho])
      · obtain ⟨r, rfl⟩ := h'
        obtain ⟨s, he⟩ := h
        rw [List.append_assoc, List.append_cancel_left_eq] at he
        have hr := ih.1 r ⟨s, he⟩ (fun h => hn (h.trans (List.suffix_append _ _).isInfix))
        simpa [ho] using hr
    · have h := suffix_of_suffix_append (hf.trans (List.prefix_append (perfectWord n) (code _)).isInfix)
        (u := code (opening (n+1)) ++ perfectWord n) (w := w)
        (by simpa [List.append_assoc] using hw) hn
      rcases List.suffix_or_suffix_of_suffix h (List.suffix_append _ _) with h' | h'
      · exact (leaves_le_of_infix h'.isInfix).trans (by simp [hc])
      · obtain ⟨r, rfl⟩ := h'
        obtain ⟨s, he⟩ := h
        rw [← List.append_assoc, List.append_cancel_right_eq] at he
        have hr := ih.2.1 r ⟨s, he⟩ (fun h => hn (h.trans (List.prefix_append _ _).isInfix))
        simpa [hc] using hr
    · intro w hw hn
      rcases List.infix_append_iff.mp hw with h | h | ⟨x,y,rfl,hx,hy⟩
      · exact ih.2.2 _ h hn
      · exact ih.2.2 _ h hn
      · rw [leaves_append]
        exact Nat.add_le_add
          (ih.2.1 _ hx (fun h => hn (h.trans (List.prefix_append _ _).isInfix)))
          (ih.1 _ hy (fun h => hn (h.trans (List.suffix_append _ _).isInfix)))

theorem leaves_le_of_periodic {d : ℕ} (hd : 0 < d) {w : Word} (hp : Periodic d w)
    {n : ℕ} (hw : w <:+: double (perfectWord n)) : leaves w ≤ 2^d + 2^d + (2^d + 2^d) := by
  have bound (u : Word) (hu : u <:+: w) (ht : u <:+: perfectWord n) :
      leaves u ≤ 2^d + 2^d :=
    (leaves_le_of_not_infix d n).2.2 u ht (fun h => not_periodic_perfectWord hd (hp.of_infix (h.trans hu)))
  have left (u : Word) (hu : u <:+: w) (ht : u <:+: perfectWord n ++ [sep]) :
      leaves u ≤ 2^d + 2^d :=
    by
      rcases List.infix_append_iff.mp ht with h | h | ⟨x,y,rfl,hx,hy⟩
      · exact bound _ hu h
      · exact (leaves_le_of_infix h).trans (by simp [leaves])
      · rw [leaves_append]
        have hy' := leaves_le_of_infix hy.isInfix
        have hx' := bound x ((List.prefix_append _ _).isInfix.trans hu) hx.isInfix
        have hs : leaves [sep] = 0 := by simp [leaves]
        omega
  rcases List.infix_append_iff.mp hw with h | h | ⟨x,y,rfl,hx,hy⟩
  · exact (left _ (List.infix_refl _) h).trans (Nat.le_add_right ..)
  · exact (bound _ (List.infix_refl _) h).trans (Nat.le_add_left ..)
  · rw [leaves_append]
    exact Nat.add_le_add (left _ (List.prefix_append _ _).isInfix hx.isInfix)
      (bound _ (List.suffix_append _ _).isInfix hy.isInfix)
/-- A uniform bound on the leaves of any factor also occurring in a selected word. -/
def Thin (C : ℕ) (w : Word) : Prop :=
  ∀ (n : ℕ) (s : Word), s <:+: w → s <:+: double (perfectWord n) → leaves s ≤ C

theorem Thin.of_infix {C : ℕ} {u v : Word} (h : Thin C v) (hf : u <:+: v) : Thin C u :=
  fun n s hs ht => h n s (hs.trans hf) ht

theorem Thin.append {C D : ℕ} {u v : Word} (hu : Thin C u) (hv : Thin D v) :
    Thin (C+D) (u ++ v) := by
  intro n s hs ht
  rcases List.infix_append_iff.mp hs with h | h | ⟨x,y,rfl,hx,hy⟩
  · exact (hu n _ h ht).trans (Nat.le_add_right ..)
  · exact (hv n _ h ht).trans (Nat.le_add_left ..)
  · rw [leaves_append]
    exact Nat.add_le_add (hu n x hx.isInfix ((List.prefix_append _ _).isInfix.trans ht))
      (hv n y hy.isInfix ((List.suffix_append _ _).isInfix.trans ht))

theorem thin_of_length_le {C : ℕ} {w : Word} (hw : w.length ≤ C) : Thin C w :=
  fun _ _ h _ => (leaves_le_of_infix h).trans (List.count_le_length.trans hw)

theorem thin_of_periodic_drop {d k : ℕ} (hd : 0 < d) {w : Word} (hp : Periodic d (w.drop k)) :
    Thin (k + (2^d + 2^d + (2^d + 2^d))) w := by
  have h := (thin_of_length_le (w := w.take k) (C := k) (by simp)).append
    (show Thin (2^d + 2^d + (2^d + 2^d)) (w.drop k) from
      fun _ _ h1 h2 => leaves_le_of_periodic hd (hp.of_infix h1) h2)
  rwa [List.take_append_drop] at h

private theorem periodic_drop_of_prefix {u v w x : Word} (h : u.length < v.length)
    (hu : x <+: u ++ w) (hv : x <+: v ++ w) :
    Periodic (v.length - u.length) (x.drop u.length) := by
  intro i hi
  simp only [List.getElem_drop]
  have h1 : u.length + i < x.length := by simp at hi; omega
  have h2 : u.length + (i + (v.length - u.length)) < x.length := by simp at hi; omega
  rw [hu.getElem h1, hv.getElem h2, List.getElem_append_right (by omega),
    List.getElem_append_right (by omega)]
  congr 1
  omega

theorem prefix_of_prefix_of_length_le {u v w : Word} (hu : u <+: w) (hv : v <+: w)
    (h : u.length ≤ v.length) : u <+: v := by
  rcases List.prefix_or_prefix_of_prefix hu hv with h' | h'
  · exact h'
  · rw [h'.eq_of_length (Nat.le_antisymm h'.length_le h)]

/-- Two independent choices in a nested copy. No common primitive root is needed. -/
theorem exists_thin_of_append_eq_append {Y Z : Type} [Nonempty Y] [Nonempty Z]
    (u v : Y → Word) (w x : Z → Word)
    (he : ∀ y z, u y ++ w z = x z ++ v y)
    (hu : ∀ k, ∃ y, k < (u y).length) (hx : ∀ k, ∃ z, k < (x z).length) :
    ∃ C, (∀ y, Thin C (u y) ∧ Thin C (v y)) ∧
      ∀ z, Thin C (w z ++ [sep] ++ x z) := by
  let y₁ := Classical.arbitrary Y
  let z₀ := Classical.arbitrary Z
  obtain ⟨y₂, hy⟩ := hu (u y₁).length
  let d := (u y₂).length - (u y₁).length
  have hd : 0 < d := by unfold d; omega
  let B := (u y₁).length + (2^d + 2^d + (2^d + 2^d))
  have tx (z : Z) : Thin B (x z) := by
    apply thin_of_periodic_drop hd
    apply periodic_drop_of_prefix hy
    · rw [he]; exact List.prefix_append _ _
    · rw [he]; exact List.prefix_append _ _
  have tu (y : Y) : Thin B (u y) := by
    obtain ⟨z, hz⟩ := hx (u y).length
    have h : x z <+: u y ++ w z := by rw [he]; exact List.prefix_append _ _
    exact (tx z).of_infix (prefix_of_prefix_of_length_le (List.prefix_append _ _) h hz.le).isInfix
  have tv (y : Y) : Thin (B + (w z₀).length) (v y) := by
    apply ((tu y).append (thin_of_length_le le_rfl)).of_infix
    rw [he]
    exact (List.suffix_append _ _).isInfix
  have tw (z : Z) : Thin (B + (v y₁).length) (w z) := by
    apply ((tx z).append (thin_of_length_le le_rfl)).of_infix
    rw [← he]
    exact (List.suffix_append _ _).isInfix
  refine ⟨B + (w z₀).length + (B + (v y₁).length + 1 + B), ?_, ?_⟩
  · intro y
    exact ⟨fun n s h1 h2 => (tu y n s h1 h2).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),
      fun n s h1 h2 => (tv y n s h1 h2).trans (Nat.le_add_right ..)⟩
  · intro z n s h1 h2
    exact ((((tw z).append (thin_of_length_le (w := [sep]) (C := 1) le_rfl)).append (tx z))
      n s h1 h2).trans (Nat.le_add_left ..)

end Mcflwn
