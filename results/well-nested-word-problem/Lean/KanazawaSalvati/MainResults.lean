import KanazawaSalvati.ResidualStep
import KanazawaSalvati.Targets
import KanazawaSalvati.Relabel

/-!
Closed proofs of Theorem A and the combinatorial reformulation. The proof uses
finite representative annotations directly in a derivation induction. Arbitrary
well-nested bodies are assembled by binary insertion, so no separate binary
normal-form theorem is assumed.
-/

namespace WellNestedWordProblem.MCFG

theorem _root_.WellNestedMCFG.Grammar.derives_residual {α β N : Type*} [Finite α] [Finite N] [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) {r : ℕ}
    (hb : ∀ c : RuleConfiguration weight G hr hwn hker,
      (WellNestedMCFG.vars (configurationTerms weight G hr hwn hker c)).length ≤ r ∧
      (configurationTerms weight G hr hwn hker c).length +
        (WellNestedMCFG.terminals (configurationTerms weight G hr hwn hker c)).length ≤ r)
    {A : N} {ws : WellNestedMCFG.Tuple α} (h : G.Derives A ws) :
    ResidualJudgment weight G hr hwn hker r A ws := by
  refine WellNestedMCFG.Grammar.Derives.rec
    (motive_1 := fun A ws _ => ResidualJudgment weight G hr hwn hker r A ws)
    (motive_2 := fun As args _ =>
      List.Forall₂ (ResidualJudgment weight G hr hwn hker r) As args) ?_ .nil ?_ h
  · intro p hp args _ ih
    exact residual_step weight G hr hwn hker hb p hp args ih
  · intro A ws As args _ _ ihA ihargs
    exact .cons ihA ihargs

theorem _root_.WellNestedMCFG.Grammar.reduced_language_simulation {α β N : Type*} [Finite α] [Finite N]
    [AddCommGroup β] (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced)
    (hwn : G.WellNested) (hker : G.language ⊆ kernel weight) :
    ∃ r, 0 < r ∧ G.language ⊆ universalLanguage weight r := by
  obtain ⟨r, hp, hb⟩ := residual_bound weight G hr hwn hker
  refine ⟨r, hp, ?_⟩
  intro w hw
  obtain ⟨name, hname, pieces, hlen, he, hu⟩ := G.derives_residual weight hr hwn hker hb hw
  have hrepmem := name.2.1.property
  have hvName : G.nonterminalValue weight hr hwn hker name.1 = 0 := by
    rw [hname]
    exact G.nonterminalValue_start weight hr hwn hker
  have hrep : name.2.1.val = [] := by
    simpa only [hvName, representatives_zero, Set.mem_singleton_iff] using hrepmem
  have hm : name.2.2.markers = [] := by
    apply List.length_eq_zero_iff.mp
    have hml := name.2.2.marker_length
    have hrepLen : name.2.1.val.length = 0 := by rw [hrep]; rfl
    have ha : G.arity name.1 = 1 := by rw [hname, G.start_arity]
    omega
  rw [hm] at hlen he
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hv : v = w := List.singleton_inj.mp he
  subst v
  exact ⟨pad r [w], hu, by simp⟩

/-- Theorem A for an arbitrary finite type of nonterminals. -/
theorem theorem_a_grammar {α β N : Type*} [Finite α] [Finite N] [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) :
    ∃ r, ∃ hr : 0 < r,
      G.language ⊆ (universalGrammar weight r hr).language ∧
      (universalGrammar weight r hr).language ⊆ kernel weight := by
  by_cases hne : G.language.Nonempty
  · let H := G.reduce hne
    have hH : H.WellNested := WellNestedMCFG.Grammar.reduce_wellNested hwn hne
    have hHker : H.language ⊆ kernel weight := by rw [WellNestedMCFG.Grammar.reduce_language]; exact hker
    obtain ⟨r, hr, hsim⟩ := H.reduced_language_simulation weight (G.reduce_reduced hne) hH hHker
    refine ⟨r, hr, ?_, universalGrammar_subset_kernel weight hr⟩
    rw [universalGrammar_language, ← G.reduce_language hne]
    exact hsim
  · refine ⟨1, by decide, ?_, universalGrammar_subset_kernel weight (by decide)⟩
    intro w hw
    exact False.elim (hne ⟨w, hw⟩)

/-- Theorem A, without any unproved normal-form or simulation parameter. -/
theorem theorem_a {α β : Type*} [Finite α] [AddCommGroup β] (weight : α → β) :
    TheoremA weight :=
  fun _ G hwn hker => theorem_a_grammar weight G hwn hker

/-- Enumerating nonterminals imposes no extra restriction on the language class. -/
theorem isWellNestedMCFL_of_finite_grammar {α N : Type*} [Finite N]
    (G : WellNestedMCFG.Grammar α N) (hwn : G.WellNested) : WellNestedMCFG.IsWellNestedMCFL G.language := by
  obtain ⟨n, e, he⟩ := G.enumerate
  exact ⟨n, G.relabel e, WellNestedMCFG.Grammar.relabel_wellNested hwn e, he⟩

/-- The three conditions in Corollary `cor:combinatorial-reformulation`. -/
theorem combinatorial_reformulation :
    (¬ WellNestedMCFG.IsWellNestedMCFL MIX ↔
      ∀ r, ∀ hr : 0 < r, (universalGrammar mixWeight r hr).language ⊂ MIX) ∧
    ((∀ r, ∀ hr : 0 < r, (universalGrammar mixWeight r hr).language ⊂ MIX) ↔
      ∀ r, 0 < r → concatA r ⊂ MIX) :=
  combinatorial_reformulation_of_theoremA (theorem_a mixWeight)

/-- The explicit missing-word formulation in the Introduction. -/
theorem combinatorial_missing_word :
    ¬ WellNestedMCFG.IsWellNestedMCFL MIX ↔
      ∀ r, 0 < r → ∃ w ∈ MIX, ∀ ws, A r ws → ws.flatten ≠ w := by
  have hmain : ¬ WellNestedMCFG.IsWellNestedMCFL MIX ↔ ∀ r, 0 < r → concatA r ⊂ MIX :=
    combinatorial_reformulation.1.trans combinatorial_reformulation.2
  rw [hmain]
  constructor
  · intro h r hr
    exact (proper_iff_missing_word hr).mp (h r hr)
  · intro h r hr
    exact (proper_iff_missing_word hr).mpr (h r hr)

/-- The manuscript's homomorphism presentation, including `β = Fin d → ℤ`. -/
theorem theorem_a_homomorphism {α β N : Type*} [Finite α] [Finite N] [AddCommGroup β]
    (ψ : WellNestedMCFG.Word α → β) (h0 : ψ [] = 0) (hadd : ∀ u v, ψ (u ++ v) = ψ u + ψ v)
    (G : WellNestedMCFG.Grammar α N) (hwn : G.WellNested)
    (hker : G.language ⊆ {w | ψ w = 0}) :
    ∃ r, ∃ hr : 0 < r,
      G.language ⊆ (universalGrammar (fun a => ψ [a]) r hr).language ∧
      (universalGrammar (fun a => ψ [a]) r hr).language ⊆ {w | ψ w = 0} := by
  have he : kernel (fun a => ψ [a]) = {w | ψ w = 0} := by
    ext w
    change value (fun a => ψ [a]) w = 0 ↔ ψ w = 0
    constructor
    · intro h; exact (hom_eq_value ψ h0 hadd w).trans h
    · intro h; exact (hom_eq_value ψ h0 hadd w).symm.trans h
  obtain ⟨r, hr, hG, hU⟩ := theorem_a_grammar (fun a => ψ [a]) G hwn (he ▸ hker)
  exact ⟨r, hr, hG, he ▸ hU⟩

end WellNestedWordProblem.MCFG
