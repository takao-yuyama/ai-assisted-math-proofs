import KanazawaSalvati.Layouts
import KanazawaSalvati.UniversalSemantics
import Mathlib.Data.Set.Finite.List

/-! Algebraic and finite-type properties of the layouts in Appendix C. -/

namespace WellNestedWordProblem.MCFG

theorem option_list_length {α : Type*} (markers : List (Option α)) :
    markers.length = (markers.filterMap id).length + markers.countP Option.isNone := by
  induction markers with
  | nil => rfl
  | cons m markers ih => cases m <;> simp [ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem instantiate_length {α γ : Type*} (embed : α → γ)
    (markers : List (Option α)) (pieces : WellNestedMCFG.Tuple γ)
    (h : pieces.length = markers.length + 1) :
    (instantiate embed markers pieces).length = markers.countP Option.isNone + 1 := by
  induction markers generalizing pieces with
  | nil =>
    cases pieces with
    | nil => simp at h
    | cons w ws => rfl
  | cons m markers ih =>
    cases pieces with
    | nil => simp at h
    | cons w ws =>
      have ht : ws.length = markers.length + 1 := by simp only [List.length_cons] at h; omega
      cases m <;> simp [instantiate, ih ws ht]

theorem value_prependWord {α β : Type*} [AddCommMonoid β] (weight : α → β)
    (u : WellNestedMCFG.Word α) (ws : WellNestedMCFG.Tuple α) (h : ws ≠ []) :
    value weight (prependWord u ws).flatten = value weight u + value weight ws.flatten := by
  cases ws with
  | nil => exact False.elim (h rfl)
  | cons w ws => simp [prependWord]

theorem value_instantiate {α γ β : Type*} [AddCommMonoid β]
    (weight : γ → β) (embed : α → γ) (markers : List (Option α)) (pieces : WellNestedMCFG.Tuple γ)
    (h : pieces.length = markers.length + 1) :
    value weight (instantiate embed markers pieces).flatten =
      value weight pieces.flatten + value (fun a => weight (embed a)) (markers.filterMap id) := by
  induction markers generalizing pieces with
  | nil =>
    have hl : pieces.length = 1 := h
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [instantiate]
  | cons m markers ih =>
    cases pieces with
    | nil => simp at h
    | cons w ws =>
      have ht : ws.length = markers.length + 1 := by simp only [List.length_cons] at h; omega
      cases m with
      | none => simp [instantiate, ih ws ht, add_assoc]
      | some a =>
        have hn : instantiate embed markers ws ≠ [] := by
          intro he
          have hl := instantiate_length embed markers ws ht
          simp [he] at hl
        simp only [instantiate, value_prependWord weight _ _ hn, value_append,
          List.filterMap_cons]
        simp [ih ws ht, add_assoc, add_comm, add_left_comm]

theorem eval_prependWord {α : Type*} (args : List (WellNestedMCFG.Tuple α))
    (u : WellNestedMCFG.Term α) (ts : List (WellNestedMCFG.Term α)) :
    WellNestedMCFG.evalTerms args (prependWord u ts) =
      prependWord (u.flatMap (WellNestedMCFG.evalSymbol args)) (WellNestedMCFG.evalTerms args ts) := by
  cases ts <;> simp [WellNestedMCFG.evalTerms, prependWord, List.flatMap_append]

theorem instantiate_eval {α : Type*} (args : List (WellNestedMCFG.Tuple α))
    (markers : List (Option α)) (pieces : List (WellNestedMCFG.Term α)) :
    WellNestedMCFG.evalTerms args (instantiate (Sum.inl : α → WellNestedMCFG.Symbol α) markers pieces) =
      instantiate id markers (WellNestedMCFG.evalTerms args pieces) := by
  induction markers generalizing pieces with
  | nil => cases pieces <;> rfl
  | cons m markers ih =>
    cases pieces with
    | nil => rfl
    | cons w ws =>
      cases m with
      | none => simpa [instantiate, WellNestedMCFG.evalTerms] using congrArg (List.cons (w.flatMap (WellNestedMCFG.evalSymbol args))) (ih ws)
      | some a =>
        change WellNestedMCFG.evalTerms args (prependWord (w ++ [Sum.inl a]) (instantiate Sum.inl markers ws)) =
          prependWord (w.flatMap (WellNestedMCFG.evalSymbol args) ++ [a])
            (instantiate id markers (WellNestedMCFG.evalTerms args ws))
        rw [eval_prependWord, ih]
        simp [List.flatMap_append, WellNestedMCFG.evalSymbol]

structure Layout {α : Type*} (u : WellNestedMCFG.Word α) (arity : ℕ) where
  markers : List (Option α)
  letters : markers.filterMap id = u
  boundaries : markers.countP Option.isNone = arity - 1

theorem Layout.marker_length {α : Type*} {u : WellNestedMCFG.Word α} {arity : ℕ} (layout : Layout u arity) :
    layout.markers.length = u.length + (arity - 1) := by
  rw [option_list_length, layout.letters, layout.boundaries]

instance instFiniteLayout {α : Type*} [Finite α] (u : WellNestedMCFG.Word α) (arity : ℕ) : Finite (Layout u arity) := by
  let : Finite {m : List (Option α) // m.length = u.length + (arity - 1)} :=
    List.finite_length_eq (Option α) _
  apply Finite.of_injective (fun layout : Layout u arity =>
    (⟨layout.markers, layout.marker_length⟩ : {m : List (Option α) // m.length = u.length + (arity - 1)}))
  intro x y h
  have hm := congrArg Subtype.val h
  cases x; cases y
  simp only at hm
  subst hm
  rfl

end WellNestedWordProblem.MCFG
