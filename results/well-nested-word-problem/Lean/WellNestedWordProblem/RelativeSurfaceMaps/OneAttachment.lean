import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

/-! The attaching forest and exact fibres of a single identification. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

variable {V : Type}

/-- Identify `a` with `b` and retain `b` as the representative. -/
noncomputable def one (a b : V) (different : a ≠ b) : AttachmentForest Unit V where
  child _ := a
  parent _ := b
  child_injective _ _ _ := Subsingleton.elim _ _
  height v := open Classical in if v = a then 1 else 0
  descends _ := by
    classical
    simp [different.symm]

theorem one_mem_child (a b : V) (different : a ≠ b) (v : V) :
    v ∈ Set.range (one a b different).child ↔ v = a := by
  constructor
  · rintro ⟨_, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨(), rfl⟩

@[simp] theorem one_terminal_identifies (a b : V) (different : a ≠ b) :
    (one a b different).terminal a = (one a b different).terminal b :=
  (one a b different).terminal_child ()

theorem one_terminal_val_of_ne (a b : V) (different : a ≠ b) {v : V} (h : v ≠ a) :
    ((one a b different).terminal v).val = v := by
  let u : (one a b different).Root := ⟨v, mt ((one_mem_child a b different v).mp) h⟩
  exact congrArg Subtype.val ((one a b different).terminal_root u)

theorem one_terminal_val_drop (a b : V) (different : a ≠ b) :
    ((one a b different).terminal a).val = b := by
  rw [one_terminal_identifies]
  exact one_terminal_val_of_ne a b different different.symm

theorem one_terminal_eq_iff (a b : V) (different : a ≠ b) (u v : V) :
    (one a b different).terminal u = (one a b different).terminal v ↔
      u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  constructor
  · intro same
    have eq := congrArg Subtype.val same
    by_cases hu : u = a
    · subst u
      by_cases hv : v = a
      · exact Or.inl hv.symm
      · rw [one_terminal_val_drop, one_terminal_val_of_ne _ _ _ hv] at eq
        exact Or.inr (Or.inl ⟨rfl, eq.symm⟩)
    · by_cases hv : v = a
      · subst v
        rw [one_terminal_val_of_ne _ _ _ hu, one_terminal_val_drop] at eq
        exact Or.inr (Or.inr ⟨eq, rfl⟩)
      · rw [one_terminal_val_of_ne _ _ _ hu, one_terminal_val_of_ne _ _ _ hv] at eq
        exact Or.inl eq
  · rintro (h | ⟨one_eq, two_eq⟩ | ⟨one_eq, two_eq⟩)
    · exact congrArg (one a b different).terminal h
    · rw [one_eq, two_eq, one_terminal_identifies]
    · rw [one_eq, two_eq, one_terminal_identifies]

theorem one_terminal_surjective (a b : V) (different : a ≠ b) :
    Function.Surjective (one a b different).terminal :=
  fun v => ⟨v.val, (one a b different).terminal_root v⟩

@[simp] theorem one_card_root [Finite V] (a b : V) (different : a ≠ b) :
    Nat.card (one a b different).Root + 1 = Nat.card V := by
  simpa only [Nat.card_unique] using (one a b different).card_root_add

end WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.one_terminal_eq_iff
