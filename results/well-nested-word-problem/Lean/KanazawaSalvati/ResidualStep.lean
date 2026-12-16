import KanazawaSalvati.ResidualChildren

/-! One derivation step of the direct neutralization and simulation proof. -/

namespace WellNestedWordProblem.MCFG

section
variable {α β N : Type*} [Finite α] [Finite N] [AddCommGroup β]
variable (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
  (hker : G.language ⊆ kernel weight)

local notation "Name" => NeutralName weight G hr hwn hker

omit [Finite N] in
theorem residual_step {r : ℕ}
    (hb : ∀ c : RuleConfiguration weight G hr hwn hker,
      (WellNestedMCFG.vars (configurationTerms weight G hr hwn hker c)).length ≤ r ∧
      (configurationTerms weight G hr hwn hker c).length +
        (WellNestedMCFG.terminals (configurationTerms weight G hr hwn hker c)).length ≤ r)
    (p : WellNestedMCFG.Rule α N) (hp : p ∈ G.rules) (args : List (WellNestedMCFG.Tuple α))
    (ih : List.Forall₂ (ResidualJudgment weight G hr hwn hker r) p.body args) :
    ResidualJudgment weight G hr hwn hker r p.head (WellNestedMCFG.evalTerms args p.terms) := by
  obtain ⟨states, htags, hchildren⟩ := choose_residual_children weight G hr hwn hker ih
  let layouts := childLayouts weight G hr hwn hker states
  let newArgs := states.map Prod.snd
  let ts := replaceTerms (bodyReplacement layouts) p.terms
  have hstates : states.length = p.body.length := by simpa using congrArg List.length htags
  have hlayouts : layouts.length = p.body.length := by simpa [layouts, childLayouts] using hstates
  have htslen : ts.length = G.arity p.head :=
    (replaceTerms_length _ _).trans (G.valid p hp).1
  have htsne : ts ≠ [] := by
    intro he
    have hh := G.arity_pos p.head
    simp [he] at htslen
    omega
  have holdOrder : ∀ i, ((WellNestedMCFG.vars p.terms).filter (fun v => v.1 == i)).map Prod.snd =
      List.range (bodyTemplate layouts i).length := by
    apply (hwn p hp).order_forall
    · intro i hi
      exact childTemplate_arity weight G hr hwn hker states p.body htags i hi
    · intro i hi
      have hil : ¬ i < layouts.length := by rw [hlayouts]; omega
      simp [bodyTemplate, hil]
  have horder : ∀ i, ((WellNestedMCFG.vars ts).filter (fun v => v.1 == i)).map Prod.snd =
      List.range ((newArgs.getD i []).length) := by
    intro i
    have hh := bodyReplacement_order layouts p.terms holdOrder i
    change _ = List.range (((states.map Prod.snd).getD i []).length)
    rw [residualChildren_width weight G hr hwn hker hchildren i]
    change _ = List.range (if hi : i < layouts.length then (layouts[i]'hi).length + 1 else 0)
    by_cases hi : i < layouts.length
    · simpa only [dite_eq_left hi] using hh
    · simpa only [dite_eq_right hi, List.range_zero] using hh
  have hcross : WellNestedMCFG.NoAlternation ((WellNestedMCFG.vars ts).map Prod.fst) :=
    bodyReplacement_noAlternation layouts p.terms (hwn p hp).noAlternation
  have hvalue : value weight (WellNestedMCFG.terminals ts) = G.nonterminalValue weight hr hwn hker p.head :=
    annotated_terminal_value weight G hr hwn hker states p hp htags
  let c : RuleConfiguration weight G hr hwn hker :=
    ⟨⟨p, hp⟩, ⟨states.map Prod.fst, by simpa using hstates⟩⟩
  have hcfg : configurationTerms weight G hr hwn hker c = ts := by
    dsimp [configurationTerms, c, ts, layouts]
    rw [← childLayouts_names]
  have hbound := hb c
  rw [hcfg] at hbound
  obtain ⟨u, hu, hus⟩ := exists_representative weight (WellNestedMCFG.terminals ts)
  rw [hvalue] at hu
  obtain ⟨layout, pieces, hpieces, hinst⟩ := split_tuple_representative ts htsne hus
  have hvars : WellNestedMCFG.vars pieces = WellNestedMCFG.vars ts := by rw [← hinst, vars_instantiate _ _ hpieces]
  have hzero : value weight (WellNestedMCFG.terminals pieces) = 0 := by
    have hh := value_instantiate weight id layout.markers (WellNestedMCFG.evalTerms [] pieces)
      (by simpa [WellNestedMCFG.evalTerms] using hpieces)
    rw [← instantiate_eval, hinst, evalTerms_empty_flatten, evalTerms_empty_flatten,
      layout.letters] at hh
    change value weight (WellNestedMCFG.terminals ts) = value weight (WellNestedMCFG.terminals pieces) + value weight u at hh
    rw [hvalue, hu.1] at hh
    exact add_right_cancel (hh.symm.trans (zero_add _).symm)
  have hslots : pieces.length + (WellNestedMCFG.terminals pieces).length ≤ r := by
    have hh := terminals_length_instantiate layout.markers pieces hpieces
    rw [hinst, layout.letters] at hh
    have hm := layout.marker_length
    have hp := List.length_pos_iff.mpr htsne
    omega
  have hpiecesne : pieces ≠ [] := by intro he; simp [he] at hpieces
  have hsim := simulate_terms weight newArgs
    (residualChildren_universal weight G hr hwn hker hchildren) pieces hpiecesne
    (hvars ▸ hcross) (fun i => hvars ▸ horder i) hzero
    (by simpa only [hvars] using hbound.1) hslots
  let headLayout : Layout u (G.arity p.head) :=
    ⟨layout.markers, layout.letters, layout.boundaries.trans (congrArg (fun n => n - 1) htslen)⟩
  let name : Name := ⟨p.head, ⟨⟨u, hu⟩, headLayout⟩⟩
  refine ⟨name, rfl, WellNestedMCFG.evalTerms newArgs pieces, ?_, ?_, hsim⟩
  · simpa only [name, headLayout, WellNestedMCFG.evalTerms, List.length_map] using hpieces
  · change instantiate id layout.markers (WellNestedMCFG.evalTerms newArgs pieces) = WellNestedMCFG.evalTerms args p.terms
    rw [← instantiate_eval, hinst]
    exact eval_bodyReplacement layouts args newArgs p.terms
      (residualChildren_semantics weight G hr hwn hker hchildren)

end

end WellNestedWordProblem.MCFG
