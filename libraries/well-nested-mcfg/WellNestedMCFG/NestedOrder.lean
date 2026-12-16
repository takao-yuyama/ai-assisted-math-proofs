import WellNestedMCFG.Grammar
import Mathlib.Data.List.Pairwise

/-! The interval-block property of noncrossing sequences of body indices. -/

namespace WellNestedMCFG

/-- There is no crossing pair of components of distinct children. -/
def NoCrossing (vs : List Variable) : Prop :=
  ∀ i i' j k j' k', i ≠ i' → j < k → j' < k' →
    ¬ [(i, j), (i', j'), (i, k), (i', k')].Sublist vs

def NoAlternation {α : Type*} (xs : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ [a, b, a, b].Sublist xs

theorem NoAlternation.sublist {α : Type*} {xs ys : List α}
    (h : NoAlternation ys) (hs : xs.Sublist ys) : NoAlternation xs :=
  fun a b hab hp => h a b hab (hp.trans hs)

theorem split_first {α : Type*} [DecidableEq α] {a : α} {xs : List α}
    (h : a ∈ xs) : ∃ before after, a ∉ before ∧ xs = before ++ a :: after := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    by_cases he : a = b
    · subst b; exact ⟨[], xs, by simp, rfl⟩
    · obtain ⟨before, after, hn, rfl⟩ := ih (by simpa [he] using h)
      exact ⟨b :: before, after, by simp [he, hn], rfl⟩

/-- Every nonempty noncrossing partition has an entire class in one interval. -/
theorem NoAlternation.interval {α : Type*} [DecidableEq α] {xs : List α}
    (h : NoAlternation xs) (hne : xs ≠ []) :
    ∃ a before after k, 0 < k ∧ xs = before ++ List.replicate k a ++ after ∧
      a ∉ before ∧ a ∉ after := by
  induction hl : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons a tail =>
      by_cases ha : a ∈ tail
      · obtain ⟨middle, rest, ham, rfl⟩ := split_first ha
        cases middle with
        | nil =>
          have ht : NoAlternation (a :: rest) := h.sublist (List.sublist_cons_self _ _)
          obtain ⟨b, before, after, k, hk, he, hb, hb'⟩ :=
            ih (a :: rest).length (by simp only [List.nil_append, List.length_cons] at hl ⊢; omega)
              ht (by simp) rfl
          by_cases hab : a = b
          · subst b
            have he0 : before = [] := by
              cases before with
              | nil => rfl
              | cons c cs =>
                have hac : a = c := (List.cons.inj he).1
                exact False.elim (hb (by simp [hac]))
            subst before
            refine ⟨a, [], after, k + 1, by omega, ?_, by simp, hb'⟩
            simpa [List.replicate_succ, List.append_assoc] using congrArg (List.cons a) he
          · refine ⟨b, [a] ++ before, after, k, hk, ?_, ?_, hb'⟩
            · simpa using congrArg (List.cons a) he
            · simp [hb, Ne.symm hab]
        | cons c middle =>
          have hm : NoAlternation (c :: middle) := h.sublist
            (((List.prefix_append (c :: middle) (a :: rest)).sublist).cons a)
          obtain ⟨b, before, after, k, hk, he, hb, hb'⟩ :=
            ih (c :: middle).length (by simp only [List.length_cons, List.length_append] at hl ⊢; omega)
              hm (by simp) rfl
          have hbm : b ∈ c :: middle := by
            rw [he]
            simp [List.mem_replicate, Nat.ne_of_gt hk]
          have hab : a ≠ b := by intro heq; exact ham (heq ▸ hbm)
          have hbr : b ∉ rest := by
            intro hbr
            have hp : [a, b, a, b].Sublist (a :: ((c :: middle) ++ a :: rest)) := by
              exact .cons_cons a ((List.singleton_sublist.mpr hbm).append
                (.cons_cons a (List.singleton_sublist.mpr hbr)))
            exact h a b hab hp
          refine ⟨b, a :: before, after ++ a :: rest, k, hk, ?_, ?_, ?_⟩
          · simp [he, List.append_assoc]
          · simp [hb, Ne.symm hab]
          · simp [hb', hbr, Ne.symm hab]
      · exact ⟨a, [], tail, 1, by decide, by simp, by simp, ha⟩

theorem NoCrossing.noAlternation {vs : List Variable} (hc : NoCrossing vs)
    (ho : ∀ i, ((vs.filter (fun v => v.1 == i)).map Prod.snd).Pairwise (· < ·)) :
    NoAlternation (vs.map Prod.fst) := by
  intro i i' hne hs
  obtain ⟨l, hl, he⟩ := List.sublist_map_iff.mp hs
  have he := he.symm
  obtain ⟨a, l, rfl, ha, he⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨b, l, rfl, hb, he⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨c, l, rfl, hc', he⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨d, l, rfl, hd, he⟩ := List.map_eq_cons_iff.mp he
  have hz : l = [] := List.map_eq_nil_iff.mp he
  subst l
  have h₁ := (hl.filter (fun v => v.1 == i)).map Prod.snd
  have h₂ := (hl.filter (fun v => v.1 == i')).map Prod.snd
  simp [ha, hb, hc', hd, hne, Ne.symm hne] at h₁ h₂
  have hac := (ho i).forall_sublist h₁
  have hbd := (ho i').forall_sublist h₂
  apply hc i i' a.2 c.2 b.2 d.2 hne hac hbd
  convert hl using 1; simp [List.cons.injEq, Prod.ext_iff, ha, hb, hc', hd]

theorem mem_bodyVariables_lt {N : Type*} (arity : N → ℕ) (body : List N)
    {v : Variable} (hv : v ∈ bodyVariables arity body) : v.1 < body.length := by
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
  subst v
  exact (List.mem_zipIdx' hp).1

theorem Rule.WellNested.noAlternation {α N : Type*} {arity : N → ℕ}
    {p : Rule α N} (h : p.WellNested arity) : NoAlternation ((vars p.terms).map Prod.fst) := by
  apply NoCrossing.noAlternation h.2.2
  intro i
  by_cases hi : i < p.body.length
  · rw [h.2.1 i hi]
    exact List.pairwise_lt_range
  · have he : (vars p.terms).filter (fun v => v.1 == i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      have hvi := mem_bodyVariables_lt arity p.body (h.1.mem_iff.mp hv)
      simpa only [beq_iff_eq] using (show v.1 ≠ i by omega)
    simp [he]

end WellNestedMCFG
