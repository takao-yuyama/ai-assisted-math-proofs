import KanazawaSalvati.FiniteRank.Radial
import KanazawaSalvati.FiniteRank.Certificate
import KanazawaSalvati.FiniteRank.ForkChord
import KanazawaSalvati.MainResults

/-!
For every positive finite rank, a finite three-letter MIX word is absent
from the ordinary linear reading of the tuple closure of the manuscript.
The quantifier order is ∀ r, ∃ w. No numerical bound on |w| is claimed.
-/

namespace WellNestedWordProblem.MCFG

/-- One word supplies counterexamples at every positive uniform stretch. -/
theorem exists_mix_stretches_not_concatA (r : ℕ) (hr : 0 < r) :
    ∃ w ∈ MIX, ∀ m > 0, FiniteRank.stretch m w ∈ MIX ∧ FiniteRank.stretch m w ∉ concatA r := by
  obtain ⟨C,_⟩ := FiniteRank.Polygon.exists_obstruction r hr 1 zero_lt_one
  exact C.missing_stretches

/-- A missing word for every finite positive tuple rank. -/
theorem exists_mix_not_concatA (r : ℕ) (hr : 0 < r) : ∃ w ∈ MIX, w ∉ concatA r := by
  obtain ⟨_,_,_,W,hw,missing,_⟩ := FiniteRank.Polygon.missing_approximants_square r hr
    1 zero_lt_one 1 zero_lt_one
  exact ⟨W.word,hw,missing⟩

theorem concatA_ssubset_mix (r : ℕ) (hr : 0 < r) : concatA r ⊂ MIX := by
  obtain ⟨w,hw,hn⟩ := exists_mix_not_concatA r hr
  exact Set.ssubset_iff_subset_ne.mpr ⟨concatA_subset_mix hr,fun he => hn (he.symm ▸ hw)⟩

theorem concatA_four_ssubset_mix : concatA 4 ⊂ MIX := concatA_ssubset_mix 4 (by decide)

/-- The three-letter Kanazawa–Salvati conjecture. -/
theorem mix_not_isWellNestedMCFL : ¬ WellNestedMCFG.IsWellNestedMCFL MIX :=
  (combinatorial_reformulation.1.trans combinatorial_reformulation.2).mpr concatA_ssubset_mix

theorem _root_.WellNestedMCFG.Grammar.wellNested_language_ne_mix {N : Type*} [Finite N] (G : WellNestedMCFG.Grammar Letter N)
    (hG : G.WellNested) : G.language ≠ MIX :=
  fun he => mix_not_isWellNestedMCFL (he ▸ isWellNestedMCFL_of_finite_grammar G hG)

end WellNestedWordProblem.MCFG
