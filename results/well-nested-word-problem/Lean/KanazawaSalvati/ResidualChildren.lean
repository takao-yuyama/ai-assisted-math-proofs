import KanazawaSalvati.ResidualData

namespace WellNestedWordProblem.MCFG

section
variable {α β N : Type*} [AddCommGroup β]
variable (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
  (hker : G.language ⊆ kernel weight)

local notation "Name" => NeutralName weight G hr hwn hker

def childLayouts (states : List (Name × WellNestedMCFG.Tuple α)) : List (List (Option α)) :=
  states.map (fun state => state.1.2.2.markers)

theorem childLayouts_names (states : List (Name × WellNestedMCFG.Tuple α)) :
    childLayouts weight G hr hwn hker states =
      nameLayouts weight G hr hwn hker (states.map Prod.fst) := by
  simp [childLayouts, nameLayouts, List.map_map]

theorem residualChildren_info {r : ℕ} {states : List (Name × WellNestedMCFG.Tuple α)} {args : List (WellNestedMCFG.Tuple α)}
    (h : List.Forall₂ (ResidualChild weight G hr hwn hker r) states args)
    (i : ℕ) (hi : i < states.length) :
    (states[i]'hi).2.length = (states[i]'hi).1.2.2.markers.length + 1 ∧
      instantiate id (states[i]'hi).1.2.2.markers (states[i]'hi).2 = args.getD i [] ∧
      UniversalTuples (minimalNeutral weight) r (pad r (states[i]'hi).2) := by
  have ha : i < args.length := by rw [← h.length_eq]; exact hi
  have hh := h.get hi ha
  change ResidualChild weight G hr hwn hker r (states[i]'hi) (args[i]'ha) at hh
  rw [List.getElem_eq_getD []] at hh
  exact hh

theorem residualChildren_universal {r : ℕ} {states : List (Name × WellNestedMCFG.Tuple α)} {args : List (WellNestedMCFG.Tuple α)}
    (h : List.Forall₂ (ResidualChild weight G hr hwn hker r) states args) (i : ℕ) :
    UniversalTuples (minimalNeutral weight) r (pad r ((states.map Prod.snd).getD i [])) := by
  by_cases hi : i < states.length
  · rw [← List.getElem_eq_getD (h := by simpa using hi)]
    simpa only [List.getElem_map] using (residualChildren_info weight G hr hwn hker h i hi).2.2
  · simpa [pad, List.getD, hi] using (UniversalTuples.empty (M := minimalNeutral weight) (r := r))

theorem residualChildren_semantics {r : ℕ} {states : List (Name × WellNestedMCFG.Tuple α)} {args : List (WellNestedMCFG.Tuple α)}
    (h : List.Forall₂ (ResidualChild weight G hr hwn hker r) states args) (i : ℕ) :
    WellNestedMCFG.evalTerms (states.map Prod.snd) (bodyTemplate (childLayouts weight G hr hwn hker states) i) =
      args.getD i [] := by
  by_cases hi : i < states.length
  · have hi' : i < (childLayouts weight G hr hwn hker states).length := by simpa [childLayouts] using hi
    have hh := residualChildren_info weight G hr hwn hker h i hi
    have hget : (states.map Prod.snd).getD i [] = (states[i]'hi).2 := by
      rw [← List.getElem_eq_getD (h := by simpa using hi)]
      simp
    rw [bodyTemplate, dite_eq_left hi', instantiate_eval, eval_variableTuple]
    · rw [hget]
      simpa only [childLayouts, List.getElem_map] using hh.2.1
    · rw [hget]
      simpa only [childLayouts, List.getElem_map] using hh.1
  · have ha : ¬ i < args.length := by rw [← h.length_eq]; exact hi
    simp [bodyTemplate, childLayouts, hi, WellNestedMCFG.evalTerms, List.getD, ha]

theorem residualChildren_width {r : ℕ} {states : List (Name × WellNestedMCFG.Tuple α)} {args : List (WellNestedMCFG.Tuple α)}
    (h : List.Forall₂ (ResidualChild weight G hr hwn hker r) states args) (i : ℕ) :
    ((states.map Prod.snd).getD i []).length =
      if hi : i < (childLayouts weight G hr hwn hker states).length then
        ((childLayouts weight G hr hwn hker states)[i]'hi).length + 1 else 0 := by
  by_cases hi : i < states.length
  · have hi' : i < (childLayouts weight G hr hwn hker states).length := by simpa [childLayouts] using hi
    rw [dite_eq_left hi', ← List.getElem_eq_getD (h := by simpa using hi)]
    simpa [childLayouts] using (residualChildren_info weight G hr hwn hker h i hi).1
  · simp [childLayouts, hi, List.getD]

theorem childTemplate_arity (states : List (Name × WellNestedMCFG.Tuple α)) (body : List N)
    (ht : states.map (fun state => state.1.1) = body) (i : ℕ) (hi : i < body.length) :
    (bodyTemplate (childLayouts weight G hr hwn hker states) i).length = G.arity (body[i]'hi) := by
  have his : i < states.length := by have he := congrArg List.length ht; simp only [List.length_map] at he; omega
  have hil : i < (childLayouts weight G hr hwn hker states).length := by simpa [childLayouts] using his
  have htag : (states[i]'his).1.1 = body[i]'hi := by
    have he := congrArg (fun xs : List N => xs.getD i G.start) ht
    rw [← List.getElem_eq_getD (h := by simpa using his), ← List.getElem_eq_getD (h := hi)] at he
    simpa only [List.getElem_map] using he
  rw [bodyTemplate_length, dite_eq_left hil]
  simp only [childLayouts, List.getElem_map]
  rw [(states[i]'his).1.2.2.boundaries, ← htag]
  have := G.arity_pos (states[i]'his).1.1
  omega

theorem childTemplate_value (states : List (Name × WellNestedMCFG.Tuple α)) (body : List N)
    (ht : states.map (fun state => state.1.1) = body) (i : ℕ) (hi : i < body.length) :
    value weight (WellNestedMCFG.evalTerms [] (bodyTemplate (childLayouts weight G hr hwn hker states) i)).flatten =
      G.nonterminalValue weight hr hwn hker (body[i]'hi) := by
  have his : i < states.length := by have he := congrArg List.length ht; simp only [List.length_map] at he; omega
  have hil : i < (childLayouts weight G hr hwn hker states).length := by simpa [childLayouts] using his
  have htag : (states[i]'his).1.1 = body[i]'hi := by
    have he := congrArg (fun xs : List N => xs.getD i G.start) ht
    rw [← List.getElem_eq_getD (h := by simpa using his), ← List.getElem_eq_getD (h := hi)] at he
    simpa only [List.getElem_map] using he
  rw [template_erased_value weight _ i hil]
  simp only [childLayouts, List.getElem_map]
  rw [(states[i]'his).1.2.2.letters, ← htag]
  exact (states[i]'his).1.2.1.property.1

theorem annotated_terminal_value (states : List (Name × WellNestedMCFG.Tuple α)) (p : WellNestedMCFG.Rule α N)
    (hp : p ∈ G.rules) (ht : states.map (fun state => state.1.1) = p.body) :
    value weight (WellNestedMCFG.terminals (replaceTerms
      (bodyReplacement (childLayouts weight G hr hwn hker states)) p.terms)) =
        G.nonterminalValue weight hr hwn hker p.head := by
  let layouts := childLayouts weight G hr hwn hker states
  have hlen : (erasedTemplates layouts).length = p.body.length := by
    rw [erasedTemplates_length]
    simpa [layouts, childLayouts] using congrArg List.length ht
  have ha : List.Forall₂ (fun A ws => ws.length = G.arity A) p.body (erasedTemplates layouts) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨hlen.symm, ?_⟩
    intro i hi hj
    change ((erasedTemplates layouts)[i]'hj).length = G.arity (p.body[i]'hi)
    rw [List.getElem_eq_getD [], erasedTemplates_getD]
    simp only [WellNestedMCFG.evalTerms, List.length_map]
    exact childTemplate_arity weight G hr hwn hker states p.body ht i hi
  have hm : (erasedTemplates layouts).map (fun ws => value weight ws.flatten) =
      p.body.map (G.nonterminalValue weight hr hwn hker) := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi hj
    simp only [List.getElem_map]
    rw [List.getElem_eq_getD [], erasedTemplates_getD]
    exact childTemplate_value weight G hr hwn hker states p.body ht i (by simpa using hj)
  rw [terminals_bodyReplacement, terminal_contribution_formula weight G.arity p _ (hwn p hp).1 ha,
    value_flatten_twice, hm]
  exact (G.contribution_value weight hr hwn hker hp).symm

end

end WellNestedWordProblem.MCFG
