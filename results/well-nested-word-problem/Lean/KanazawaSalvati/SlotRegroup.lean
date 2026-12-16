import KanazawaSalvati.TerminalSlots
import KanazawaSalvati.InstantiationProjection

namespace WellNestedWordProblem.MCFG

theorem appendSlots_length {α : Type*} {slots : List (Option α)} {ws : WellNestedMCFG.Tuple α}
    (h : slots.length = ws.length) : (appendSlots slots ws).length = ws.length := by
  induction slots generalizing ws with
  | nil => have he : ws = [] := by simpa using h.symm
           subst ws; rfl
  | cons a slots ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [appendSlots, ih h]

theorem appendSlots_append {α : Type*} {slots : List (Option α)} {ws : WellNestedMCFG.Tuple α}
    (h : slots.length = ws.length) (more : List (Option α)) (vs : WellNestedMCFG.Tuple α) :
    appendSlots (slots ++ more) (ws ++ vs) = appendSlots slots ws ++ appendSlots more vs := by
  induction slots generalizing ws with
  | nil => have he : ws = [] := by simpa using h.symm
           subst ws; rfl
  | cons a slots ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [appendSlots, ih h]

theorem appendSlots_padding {α : Type*} {r : ℕ} {slots : List (Option α)} {ws : WellNestedMCFG.Tuple α}
    (h : slots.length = ws.length) :
    appendSlots (slots ++ List.replicate (r - ws.length) none) (pad r ws) =
      pad r (appendSlots slots ws) := by
  rw [pad, appendSlots_append h]
  have he : appendSlots (List.replicate (r - ws.length) none)
      (List.replicate (r - ws.length) ([] : WellNestedMCFG.Word α)) = List.replicate (r - ws.length) [] :=
    appendSlots_empty (by simp) (by simp)
  rw [he, pad, appendSlots_length h]

theorem regroup_instantiation {α : Type*} (markers : List (Option α)) (pieces : WellNestedMCFG.Tuple α)
    (hl : pieces.length = markers.length + 1) :
    Regroup (appendSlots (markers ++ [none]) pieces) (instantiate id markers pieces) := by
  induction markers generalizing pieces with
  | nil =>
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
    simpa [appendSlots, instantiate] using Regroup.refl [w]
  | cons m markers ih =>
    cases pieces with
    | nil => simp at hl
    | cons w ws =>
      have ht : ws.length = markers.length + 1 := by simp only [List.length_cons] at hl; omega
      cases m with
      | none => simpa [instantiate, appendSlots] using Regroup.cons [w] (ih ws ht)
      | some a =>
        have hn : instantiate id markers ws ≠ [] := by
          intro hh; have := instantiate_length id markers ws ht; simp [hh] at this
        simpa [instantiate, appendSlots] using (ih ws ht).prepend_input (w ++ [a]) hn

theorem all_variables {α : Type*} (ss : WellNestedMCFG.Term α)
    (h : ss.filterMap (fun s => match s with | .inl a => some a | .inr _ => none) = []) :
    ss = (ss.filterMap (fun s => match s with | .inl _ => none | .inr v => some v)).map Sum.inr := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | inl a => simp at h
    | inr v => simpa using congrArg (List.cons (.inr v)) (ih h)

theorem regroup_variables {α : Type*} (ts : List (WellNestedMCFG.Term α)) (h : WellNestedMCFG.terminals ts = []) :
    Regroup ((WellNestedMCFG.vars ts).map (fun v => [Sum.inr v])) ts := by
  have he := all_variables ts.flatten h
  have hr := Regroup.singleton_flatten ts
  rw [he, List.map_map] at hr
  exact hr

end WellNestedWordProblem.MCFG
