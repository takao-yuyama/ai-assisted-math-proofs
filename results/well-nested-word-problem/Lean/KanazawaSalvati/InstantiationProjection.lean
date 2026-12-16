import KanazawaSalvati.Serialization

/-! Erasing reinstated letters preserves the order of all remaining symbols. -/

namespace WellNestedWordProblem.MCFG

theorem filterMap_prependWord {γ δ : Type*} (project : γ → Option δ)
    (u : WellNestedMCFG.Word γ) (ws : WellNestedMCFG.Tuple γ) (hne : ws ≠ []) :
    (prependWord u ws).flatten.filterMap project =
      u.filterMap project ++ ws.flatten.filterMap project := by
  cases ws with
  | nil => exact False.elim (hne rfl)
  | cons w ws => simp [prependWord, List.append_assoc]

theorem filterMap_instantiate {α γ δ : Type*} (embed : α → γ)
    (project : γ → Option δ) (he : ∀ a, project (embed a) = none)
    (markers : List (Option α)) (pieces : WellNestedMCFG.Tuple γ)
    (hl : pieces.length = markers.length + 1) :
    (instantiate embed markers pieces).flatten.filterMap project =
      pieces.flatten.filterMap project := by
  induction markers generalizing pieces with
  | nil =>
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
    rfl
  | cons m markers ih =>
    cases pieces with
    | nil => simp at hl
    | cons w ws =>
      have ht : ws.length = markers.length + 1 := by simp only [List.length_cons] at hl; omega
      cases m with
      | none => simp [instantiate, ih ws ht]
      | some a =>
        have hn : instantiate embed markers ws ≠ [] := by
          intro hh
          have := instantiate_length embed markers ws ht
          simp [hh] at this
        rw [instantiate, filterMap_prependWord project _ _ hn, ih ws ht]
        simp [he]

theorem vars_instantiate {α : Type*} (markers : List (Option α))
    (pieces : List (WellNestedMCFG.Term α)) (hl : pieces.length = markers.length + 1) :
    WellNestedMCFG.vars (instantiate (Sum.inl : α → WellNestedMCFG.Symbol α) markers pieces) = WellNestedMCFG.vars pieces :=
  filterMap_instantiate Sum.inl (fun s : WellNestedMCFG.Symbol α => match s with | .inl _ => none | .inr v => some v)
    (fun _ => rfl) markers pieces hl

theorem value_count_projection {γ δ : Type*} (project : γ → Option δ) (w : WellNestedMCFG.Word γ) :
    value (fun a => (project a).toList.length) w = (w.filterMap project).length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases he : project a <;> simp [value_cons, he, ih, Nat.add_comm]

theorem value_one_length {α : Type*} (w : WellNestedMCFG.Word α) : value (fun _ => (1 : ℕ)) w = w.length := by
  induction w <;> simp_all [Nat.add_comm]

theorem terminals_length_instantiate {α : Type*} (markers : List (Option α))
    (pieces : List (WellNestedMCFG.Term α)) (hl : pieces.length = markers.length + 1) :
    (WellNestedMCFG.terminals (instantiate (Sum.inl : α → WellNestedMCFG.Symbol α) markers pieces)).length =
      (WellNestedMCFG.terminals pieces).length + (markers.filterMap id).length := by
  let project : WellNestedMCFG.Symbol α → Option α := fun s => match s with | .inl a => some a | .inr _ => none
  have h := value_instantiate (fun s => (project s).toList.length) Sum.inl markers pieces hl
  rw [value_count_projection project, value_count_projection project] at h
  change _ = _ + value (fun _ => (1 : ℕ)) (markers.filterMap id) at h
  rw [value_one_length] at h
  exact h

end WellNestedWordProblem.MCFG
