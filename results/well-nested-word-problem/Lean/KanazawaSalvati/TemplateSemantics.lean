import KanazawaSalvati.BodyTemplates

namespace WellNestedWordProblem.MCFG

theorem evalTerms_getD {α : Type*} (args : List (WellNestedMCFG.Tuple α)) (ts : List (WellNestedMCFG.Term α)) (j : ℕ) :
    (WellNestedMCFG.evalTerms args ts).getD j [] = (ts.getD j []).flatMap (WellNestedMCFG.evalSymbol args) := by
  cases he : ts[j]? <;> simp [WellNestedMCFG.evalTerms, List.getD, he]

theorem evalTerms_empty_flatten {α : Type*} (ts : List (WellNestedMCFG.Term α)) :
    (WellNestedMCFG.evalTerms [] ts).flatten = WellNestedMCFG.terminals ts := by
  rw [WellNestedMCFG.evalTerms, Regroup.flatten_map_flatMap]
  unfold WellNestedMCFG.terminals
  induction ts.flatten with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [WellNestedMCFG.evalSymbol, ih]

theorem eval_empty_variableTuple {α : Type*} (r i : ℕ) :
    WellNestedMCFG.evalTerms ([] : List (WellNestedMCFG.Tuple α)) (variableTuple r i) = List.replicate r [] := by
  simp [WellNestedMCFG.evalTerms, variableTuple, WellNestedMCFG.evalSymbol, List.map_map, Function.comp_def,
    List.map_const']

theorem template_erased_value {α β : Type*} [AddCommMonoid β] (weight : α → β)
    (layouts : List (List (Option α))) (i : ℕ) (hi : i < layouts.length) :
    value weight (WellNestedMCFG.evalTerms [] (bodyTemplate layouts i)).flatten =
      value weight ((layouts[i]'hi).filterMap id) := by
  rw [bodyTemplate, dite_eq_left hi, instantiate_eval, eval_empty_variableTuple]
  have hh := value_instantiate weight id (layouts[i]'hi)
    (List.replicate ((layouts[i]'hi).length + 1) []) (by simp)
  simpa using hh

theorem eval_bodyReplacement {α : Type*} (layouts : List (List (Option α)))
    (oldArgs newArgs : List (WellNestedMCFG.Tuple α)) (ts : List (WellNestedMCFG.Term α))
    (he : ∀ i, WellNestedMCFG.evalTerms newArgs (bodyTemplate layouts i) = oldArgs.getD i []) :
    WellNestedMCFG.evalTerms newArgs (replaceTerms (bodyReplacement layouts) ts) = WellNestedMCFG.evalTerms oldArgs ts := by
  apply eval_replaceTerms
  intro v
  rw [bodyReplacement, ← evalTerms_getD, he v.1]
  cases v
  rfl

def erasedTemplates {α : Type*} (layouts : List (List (Option α))) : List (WellNestedMCFG.Tuple α) :=
  (List.range layouts.length).map (fun i => WellNestedMCFG.evalTerms [] (bodyTemplate layouts i))

theorem erasedTemplates_length {α : Type*} (layouts : List (List (Option α))) :
    (erasedTemplates layouts).length = layouts.length := by simp [erasedTemplates]

theorem erasedTemplates_getD {α : Type*} (layouts : List (List (Option α))) (i : ℕ) :
    (erasedTemplates layouts).getD i [] = WellNestedMCFG.evalTerms [] (bodyTemplate layouts i) := by
  by_cases hi : i < layouts.length
  · rw [← List.getElem_eq_getD (h := by simpa [erasedTemplates] using hi)]
    simp [erasedTemplates, List.getElem_map, List.getElem_range]
  · simp [erasedTemplates, List.getD, bodyTemplate, hi, WellNestedMCFG.evalTerms]

theorem terminals_bodyReplacement {α : Type*} (layouts : List (List (Option α)))
    (ts : List (WellNestedMCFG.Term α)) :
    WellNestedMCFG.terminals (replaceTerms (bodyReplacement layouts) ts) =
      (WellNestedMCFG.evalTerms (erasedTemplates layouts) ts).flatten := by
  rw [← evalTerms_empty_flatten,
    eval_bodyReplacement layouts (erasedTemplates layouts) [] ts
      (fun i => (erasedTemplates_getD layouts i).symm)]

theorem _root_.WellNestedMCFG.Rule.WellNested.order_forall {α N : Type*} {arity : N → ℕ} {p : WellNestedMCFG.Rule α N}
    (h : p.WellNested arity) (dims : ℕ → ℕ)
    (hv : ∀ i (hi : i < p.body.length), dims i = arity (p.body[i]'hi))
    (ho : ∀ i, p.body.length ≤ i → dims i = 0) :
    ∀ i, ((WellNestedMCFG.vars p.terms).filter (fun v => v.1 == i)).map Prod.snd = List.range (dims i) := by
  intro i
  by_cases hi : i < p.body.length
  · rw [h.2.1 i hi, hv i hi]
  · rw [ho i (by omega)]
    have he : (WellNestedMCFG.vars p.terms).filter (fun v => v.1 == i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hm
      have hlt := WellNestedMCFG.mem_bodyVariables_lt arity p.body (h.1.mem_iff.mp hm)
      simpa only [beq_iff_eq] using (show v.1 ≠ i by omega)
    simp [he]

end WellNestedWordProblem.MCFG
