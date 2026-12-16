import KanazawaSalvati.FiniteRank.Transfer

/-! Once a closed walk lies strictly inside an excluded neighborhood, subdividing
each directed lattice step preserves exclusion for every subdivision factor. -/

namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set

/-- Replace every occurrence of a letter by `m` copies of that letter. -/
def stretch (m : ℕ) (w : WellNestedMCFG.Word Letter) : WellNestedMCFG.Word Letter :=
  w.flatMap (List.replicate m)

@[simp] theorem stretch_one (w : WellNestedMCFG.Word Letter) : stretch 1 w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [stretch] using congrArg (a :: ·) ih

@[simp] theorem length_stretch (m : ℕ) (w : WellNestedMCFG.Word Letter) :
    (stretch m w).length = m*w.length := by
  exact replicated_length m w

/-- A neighborhood that excludes all fine walks contains a single coarse word
together with every uniform subdivision of its letters. -/
theorem exists_stretch_missing_of_exclusion {r : ℕ} {γ : PlanePath}
    (hc : Continuous γ) (hl : γ 0 = γ 7)
    (exclusion : ∃ η > 0, ∃ τ > 0, ∀ {h : ℝ} {z : Plane} (W : TimedWalk h 0 7 z z),
      (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η) →
      (∀ j < W.word.length, W.time (j+1) - W.time j ≤ τ) → W.word ∉ concatA r) :
    ∃ w ∈ MIX, ∀ m > 0, stretch m w ∈ MIX ∧ stretch m w ∉ concatA r := by
  obtain ⟨η,hη,τ,hτ,excluded⟩ := exclusion
  obtain ⟨δ,hδ,rate,z,w,subdivide⟩ := uniform_stretch_digitization hc hl hτ
    (by positivity : 0 < η/18) (by linarith : 18*(η/18) ≤ η)
  have all (m : ℕ) (hm : 0 < m) : stretch m w ∈ MIX ∧ stretch m w ∉ concatA r := by
    obtain ⟨W,word,near,tick⟩ := subdivide m hm
    change W.word = stretch m w at word
    rw [← word]
    exact ⟨W.mem_mix_of_closed (by positivity),excluded W near (fun i hi => (tick i hi).le.trans
      ((div_le_self hδ.le (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans rate))⟩
  exact ⟨w,by simpa using (all 1 (by decide)).1,all⟩

/-- One coarse word and every positive uniform stretch of it are counterexamples. -/
theorem exists_stretch_missing_of_no_chain {r : ℕ} {γ : PlanePath} {T E K : ℝ}
    (hc : Continuous γ) (hl : γ 0 = γ 7) (hT : T ≤ 7) (hE : 0 < E) (hK : 0 ≤ K)
    (hfork : Fork r γ T E K) (hn : ¬ HasChain r γ T) :
    ∃ w ∈ MIX, ∀ m > 0, stretch m w ∈ MIX ∧ stretch m w ∉ concatA r := by
  exact exists_stretch_missing_of_exclusion hc hl (excludes_fine_walks_of_no_chain hc hT hE hK hfork hn)

end WellNestedWordProblem.MCFG.FiniteRank
