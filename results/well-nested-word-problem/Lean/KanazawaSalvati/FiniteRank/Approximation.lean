import KanazawaSalvati.FiniteRank.Transfer

namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set

/-- The accuracy of the vertices and the maximum duration of one letter can
both be prescribed. The lattice scale is part of the witness. -/
def HasMissingApproximants (r : ℕ) (γ : PlanePath) : Prop :=
  ∀ ε > (0:ℝ), ∀ τ > (0:ℝ), ∃ h > (0:ℝ), ∃ z, ∃ W : TimedWalk h 0 7 z z,
    W.word ∈ MIX ∧ W.word ∉ concatA r ∧
    (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ ε) ∧
    ∀ j < W.word.length, W.time (j+1) - W.time j ≤ τ

/-- Digitize a nearby closed obstruction at the smaller of the requested
accuracy and the exclusion tolerance. -/
theorem missing_approximants_of_perturbations {r : ℕ} {base : PlanePath}
    (perturb : ∀ a > (0:ℝ), ∃ γ : PlanePath, Continuous γ ∧ γ 0 = γ 7 ∧
      (∀ t ∈ Icc (0:ℝ) 7, ‖γ t-base t‖ ≤ a) ∧
      ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ {h z} (W : TimedWalk h 0 7 z z),
        (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η) →
        (∀ j < W.word.length, W.time (j+1) - W.time j ≤ δ) → W.word ∉ concatA r) :
    HasMissingApproximants r base := by
  intro ε hε τ hτ
  obtain ⟨γ,hc,hclose,offset,η,hη,δ,hδ,exclude⟩ := perturb (ε/2) (by positivity)
  let d := min η (ε/2)
  have hd : 0 < d := lt_min hη (by positivity)
  obtain ⟨z,W,near,mesh⟩ := digitization γ hc hclose hd (lt_min hδ hτ)
    (show 0 < d/100 by positivity) le_rfl
  refine ⟨_, by positivity, z, W, W.mem_mix_of_closed (by positivity), exclude W
    (fun j hj => (near j hj).trans (min_le_left ..))
    (fun j hj => (mesh j hj).trans (min_le_left ..)), ?_,
    fun j hj => (mesh j hj).trans (min_le_right ..)⟩
  intro j hj
  have h := norm_sub_le_norm_sub_add_norm_sub (W.point j) (γ (W.time j)) (base (W.time j))
  linarith [(near j hj).trans (min_le_right η (ε/2)), offset _ (W.time_range hj)]

end WellNestedWordProblem.MCFG.FiniteRank
