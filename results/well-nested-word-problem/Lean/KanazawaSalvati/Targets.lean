import KanazawaSalvati.Combinatorial
import KanazawaSalvati.UniversalSemantics
import KanazawaSalvati.WellNested
import KanazawaSalvati.Decomposition

/-!
The statement of Theorem A and the independent logical reductions used for
the combinatorial reformulation. Closed proofs are in `MainResults.lean`.
-/

namespace WellNestedWordProblem.MCFG

def TheoremA {α β : Type*} [Finite α] [AddCommGroup β]
    (weight : α → β) : Prop :=
  ∀ n (G : WellNestedMCFG.Grammar α (Fin (n + 1))), G.WellNested → G.language ⊆ kernel weight →
    ∃ r, ∃ hr : 0 < r,
      G.language ⊆ (universalGrammar weight r hr).language ∧
      (universalGrammar weight r hr).language ⊆ kernel weight

theorem universalGrammar_subset_kernel {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) :
    (universalGrammar weight r hr).language ⊆ kernel weight := by
  rw [universalGrammar_language]
  exact universalLanguage_subset_kernel weight hr

theorem g3Grammar_tuples {r : ℕ} (hr : 0 < r) (ws : WellNestedMCFG.Tuple Letter) :
    (universalGrammar mixWeight r hr).Derives 0 ws ↔ A r ws := by
  rw [universalGrammar_tuples]
  exact g3_tuples hr ws

theorem g3Grammar_language {r : ℕ} (hr : 0 < r) :
    (universalGrammar mixWeight r hr).language = concatA r := by
  rw [universalGrammar_language, g3_language hr]

/-- This direction of the three-way reformulation is independent of Theorem A. -/
theorem not_mcfl_implies_proper (h : ¬ WellNestedMCFG.IsWellNestedMCFL MIX) :
    ∀ r, ∀ hr : 0 < r, (universalGrammar mixWeight r hr).language ⊂ MIX := by
  intro r hr
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rw [g3Grammar_language]
    exact concatA_subset_mix hr
  · intro heq
    exact h ⟨1, universalGrammar mixWeight r hr, universalGrammar_wellNested mixWeight hr, heq⟩

/-- Logical implication from Theorem A to the three-way reformulation. -/
theorem combinatorial_reformulation_of_theoremA (hA : TheoremA mixWeight) :
    (¬ WellNestedMCFG.IsWellNestedMCFL MIX ↔
      ∀ r, ∀ hr : 0 < r, (universalGrammar mixWeight r hr).language ⊂ MIX) ∧
    ((∀ r, ∀ hr : 0 < r, (universalGrammar mixWeight r hr).language ⊂ MIX) ↔
      ∀ r, 0 < r → concatA r ⊂ MIX) := by
  constructor
  · constructor
    · exact not_mcfl_implies_proper
    · intro hproper hmcfl
      obtain ⟨n, G, hG, heq⟩ := hmcfl
      have hker : G.language ⊆ kernel mixWeight := by rw [heq, mix_kernel]
      obtain ⟨r, hr, hsub, hkernel⟩ := hA n G hG hker
      have hmix : MIX ⊆ (universalGrammar mixWeight r hr).language := heq ▸ hsub
      exact (hproper r hr).2 hmix
  · constructor
    · intro h r hr
      simpa only [g3Grammar_language hr] using h r hr
    · intro h r hr
      simpa only [g3Grammar_language hr] using h r hr

end WellNestedWordProblem.MCFG
