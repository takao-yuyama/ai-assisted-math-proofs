import KanazawaSalvati.NestedOrder
import Mathlib.Data.List.Chain

namespace WellNestedWordProblem.MCFG

/-- A sequence with distinct adjacent entries uses at most one entry of each
homogeneous replacement block. -/
theorem sublist_unstutter {α γ : Type*} (color : α → γ) (blocks : α → List γ)
    (hb : ∀ a b, b ∈ blocks a → b = color a)
    {xs : List α} {p : List γ} (hp : p.IsChain (· ≠ ·))
    (hs : p.Sublist (xs.flatMap blocks)) : p.Sublist (xs.map color) := by
  induction xs generalizing p with
  | nil => simpa using hs
  | cons a xs ih =>
    obtain ⟨front, tail, he, hf, ht⟩ := List.sublist_append_iff.mp hs
    subst p
    have htail := hp.right_of_append
    cases front with
    | nil => simpa using (ih htail ht).cons (color a)
    | cons b bs =>
      have hba : b = color a := hb a b (hf.subset (by simp))
      cases bs with
      | nil => simpa [hba] using (ih htail ht).cons_cons (color a)
      | cons c cs =>
        have hca : c = color a := hb a c (hf.subset (by simp))
        have hbc := (List.isChain_cons_cons.mp hp.left_of_append).1
        exact False.elim (hbc (hba.trans hca.symm))

theorem _root_.WellNestedMCFG.NoAlternation.flatMap {α γ : Type*} (color : α → γ) (blocks : α → List γ)
    (hb : ∀ a b, b ∈ blocks a → b = color a) {xs : List α}
    (h : WellNestedMCFG.NoAlternation (xs.map color)) : WellNestedMCFG.NoAlternation (xs.flatMap blocks) := by
  intro a b hab hs
  have hp : [a, b, a, b].IsChain (· ≠ ·) := by
    simp [List.isChain_cons_cons, hab, Ne.symm hab]
  exact h a b hab (sublist_unstutter color blocks hb hp hs)

end WellNestedWordProblem.MCFG
