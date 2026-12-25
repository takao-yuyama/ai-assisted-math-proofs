import Marsh.O2Theorem
import Marsh.WellNested.IndexedSimulation

/-! The Kanazawa–Salvati conjecture and its four-letter word-problem form. -/

namespace Marsh

/-- Three-letter MIX is outside the well-nested multiple context-free languages. -/
theorem not_isWellNestedMCFL_mix :
    ¬ MCFG.IsWellNestedMCFL {w | BalancedGrammar.InMIX w} := by
  classical
  rintro ⟨_, G, hG, hLanguage⟩
  obtain ⟨s, hs, a, R, bound, language⟩ := MCFG.Grammar.exists_normalized_indexed_grammar G hG
  let _ : Fintype s := hs.fintype
  apply not_realizesMIX R a 1 bound
  intro w
  change ReturnReplay.Derives R a [] w ↔ w ∈ {v | BalancedGrammar.InMIX v}
  rw [language, hLanguage]

/-- The word problem of ℤ × ℤ over the standard symmetric generators is
outside the well-nested multiple context-free languages. -/
theorem not_isWellNestedMCFL_wordProblem :
    ¬ MCFG.IsWellNestedMCFL O2Reduction.wordProblem := by
  rintro ⟨_, G, hG, hLanguage⟩
  obtain ⟨s, hs, a, R, bound, language⟩ := MCFG.Grammar.exists_normalized_indexed_grammar G hG
  have : Finite s := hs.to_subtype
  apply not_derives_wordProblem R a 1 bound
  intro w
  change ReturnReplay.Derives R a [] w ↔ w ∈ O2Reduction.wordProblem
  rw [language, hLanguage]

end Marsh
