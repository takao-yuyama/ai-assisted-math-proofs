import KanazawaSalvati.Accessibility
import KanazawaSalvati.Contribution

/-! Constancy of the ψ-value of a useful nonterminal (Lemma nonterminal-value). -/

namespace WellNestedWordProblem.MCFG

theorem _root_.WellNestedMCFG.Grammar.Productive.forall₂_exists {α N : Type*} {G : WellNestedMCFG.Grammar α N}
    (hp : G.Productive) (body : List N) : ∃ args, List.Forall₂ G.Derives body args := by
  induction body with
  | nil => exact ⟨[], .nil⟩
  | cons A body ih =>
    obtain ⟨ws, hws⟩ := hp A
    obtain ⟨args, hargs⟩ := ih
    exact ⟨ws :: args, .cons hws hargs⟩

theorem _root_.WellNestedMCFG.Grammar.start_value {α β N : Type*} [AddCommMonoid β]
    (weight : α → β) {G : WellNestedMCFG.Grammar α N} (hker : G.language ⊆ kernel weight)
    {ws : WellNestedMCFG.Tuple α} (h : G.Derives G.start ws) : value weight ws.flatten = 0 := by
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (h.arity.trans G.start_arity)
  simpa [kernel] using hker h

theorem _root_.WellNestedMCFG.Grammar.accessible_value_context {α β N : Type*} [AddCommMonoid β]
    (weight : α → β) {G : WellNestedMCFG.Grammar α N} (hp : G.Productive) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) {A : N} (hA : G.Accessible A) :
    ∃ c : β, ∀ ws, G.Derives A ws → value weight ws.flatten + c = 0 := by
  induction hA with
  | start =>
    exact ⟨0, fun _ h => by simpa using G.start_value weight hker h⟩
  | @body p hprule hhead A hA ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨before, after, hbody⟩ := List.mem_iff_append.mp hA
    obtain ⟨prefixArgs, hprefix⟩ := WellNestedMCFG.Grammar.Productive.forall₂_exists hp before
    obtain ⟨suffixArgs, hsuffix⟩ := WellNestedMCFG.Grammar.Productive.forall₂_exists hp after
    refine ⟨value weight (WellNestedMCFG.terminals p.terms) + value weight prefixArgs.flatten.flatten +
      value weight suffixArgs.flatten.flatten + c, ?_⟩
    intro ws hws
    have hargs : List.Forall₂ G.Derives p.body (prefixArgs ++ ws :: suffixArgs) := by
      rw [hbody]
      exact List.rel_append hprefix (.cons hws hsuffix)
    have ha := hargs.imp (fun _ _ h => h.arity)
    have hderived := WellNestedMCFG.Grammar.Derives.step p hprule (prefixArgs ++ ws :: suffixArgs) hargs
    have hh := hc _ hderived
    rw [terminal_contribution_formula weight G.arity p _ (hwn p hprule).1 ha] at hh
    simpa [List.flatten_append, add_assoc, add_comm, add_left_comm] using hh

theorem _root_.WellNestedMCFG.Grammar.nonterminal_value {α β N : Type*} [AddCommGroup β]
    (weight : α → β) {G : WellNestedMCFG.Grammar α N} (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) (A : N) :
    ∃ b : β, ∀ ws, G.Derives A ws → value weight ws.flatten = b := by
  obtain ⟨c, hc⟩ := G.accessible_value_context weight hr.1 hwn hker (hr.2 A)
  refine ⟨-c, ?_⟩
  intro ws hws
  exact eq_neg_of_add_eq_zero_left (hc ws hws)

end WellNestedWordProblem.MCFG
