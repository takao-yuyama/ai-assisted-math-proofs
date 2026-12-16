import KanazawaSalvati.Mix
import KanazawaSalvati.TupleClosure

/-! The set Aᵣ and the equality of its concatenation language with G₃[r]. -/

namespace WellNestedWordProblem.MCFG

def A (r : ℕ) : WellNestedMCFG.Tuple Letter → Prop := TupleClosure {w | w.Perm [0, 1, 2]} r

def concatA (r : ℕ) : WellNestedMCFG.Language Letter := tupleLanguage (A r)

theorem g3_tuples {r : ℕ} (hr : 0 < r) (ws : WellNestedMCFG.Tuple Letter) :
    UniversalTuples (minimalNeutral mixWeight) r ws ↔ A r ws := by
  rw [minimalNeutral_mix]
  exact universalTuples_iff_tupleClosure hr ws

theorem g3_language {r : ℕ} (hr : 0 < r) :
    universalLanguage mixWeight r = concatA r := by
  ext w
  simp only [universalLanguage, concatA, tupleLanguage, Set.mem_ofPred_eq]
  exact exists_congr (fun ws => and_congr (g3_tuples hr ws) Iff.rfl)

theorem concatA_subset_mix {r : ℕ} (hr : 0 < r) : concatA r ⊆ MIX := by
  rw [← g3_language hr, ← mix_kernel]
  exact universalLanguage_subset_kernel mixWeight hr

/-- Equivalence of conditions (ii) and (iii) in the reformulation. -/
theorem grammar_tuple_proper_iff :
    (∀ r, 0 < r → universalLanguage mixWeight r ⊂ MIX) ↔
    (∀ r, 0 < r → concatA r ⊂ MIX) := by
  constructor <;> intro h r hr <;> simpa [g3_language hr] using h r hr

/-- The explicit witness formulation at the end of the Introduction. -/
theorem proper_iff_missing_word {r : ℕ} (hr : 0 < r) :
    concatA r ⊂ MIX ↔ ∃ w ∈ MIX, ∀ ws, A r ws → ws.flatten ≠ w := by
  rw [Set.ssubset_iff_subset_ne]
  have hsub := concatA_subset_mix hr
  simp only [hsub, true_and]
  constructor
  · intro hne
    by_contra h
    apply hne
    apply Set.Subset.antisymm hsub
    intro w hw
    by_contra hw'
    apply h
    refine ⟨w, hw, ?_⟩
    intro ws hws heq
    exact hw' ⟨ws, hws, heq⟩
  · rintro ⟨w, hw, hmiss⟩ heq
    have : w ∈ concatA r := heq ▸ hw
    obtain ⟨ws, hws, hflatten⟩ := this
    exact hmiss ws hws hflatten

end WellNestedWordProblem.MCFG
