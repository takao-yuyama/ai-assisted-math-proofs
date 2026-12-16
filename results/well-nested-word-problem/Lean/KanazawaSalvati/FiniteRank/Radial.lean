import KanazawaSalvati.FiniteRank.Perturbation
import KanazawaSalvati.FiniteRank.Approximation

/-! The circular construction and its extension to prescribed radial profiles. -/
namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set

/-- A simple radial base supplies the rank-one case. Subsequent ranks need only
a slope budget fixed before the prescribed duration and perturbation height. -/
theorem radial_obstruction_from {G : ℝ → ℝ} {P C : ℝ} (base : Band P C G)
    (hP : 0 ≤ P) (r : ℕ) (hr : 0 < r) :
    ∃ Q ≥ (0:ℝ), ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ A : ℝ, 0 < A →
      ∃ F : ℝ → ℝ, Band Q A F ∧ ¬ HasChain r (radial (fun x => G x+F x)) T := by
  let b := P+2*(1+max 0 C)
  have hb : 0 ≤ b := by dsimp [b]; linarith [le_max_left (0:ℝ) C]
  have lip (x : ℝ) (_ : x ∈ Icc 0 7) (y : ℝ) (hy : y ∈ Icc 0 7) :
      ‖radial G x-radial G y‖ ≤ b*|x-y| :=
    (base.radial_lip hy).trans (mul_le_mul_of_nonneg_right
      (by dsimp [b]; linarith [le_max_right (0:ℝ) C]) (abs_nonneg _))
  obtain ⟨Q,hQ,build⟩ := obstruction_by_waves hb (base.continuous_radial hP) lip
    (fun {_ _} => base.radial_simple) r hr
  refine ⟨Q,hQ,?_⟩
  intro T hT hT' A hA
  obtain ⟨F,hF,_,_,_,hn⟩ := build ∅ circle (fun _ hL => circle_waveFamily hL.le)
    (fun L _ Z _ => (continuous_const.mul (tooth_lip Z).continuous).smul continuous_circle)
    T hT hT' A hA
  have he : radial (fun x => G x+F x) = offset (radial G) circle F := by
    funext x; unfold radial offset; module
  exact ⟨F,hF,he ▸ hn⟩

/-- The unit circle is the zero-profile specialization. -/
theorem radial_obstruction (r : ℕ) (hr : 0 < r) :
    ∃ Q ≥ (0:ℝ), ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ A : ℝ, 0 < A →
      ∃ F : ℝ → ℝ, Band Q A F ∧ ¬ HasChain r (radial F) T := by
  simpa only [zero_add] using radial_obstruction_from Band.zero le_rfl r hr

/-- Counterexample walks can approximate any prescribed base in the radial
family. Half the vertex tolerance suffices for the continuous perturbation. -/
theorem missing_approximants_radial {G : ℝ → ℝ} {P C : ℝ} (base : Band P C G)
    (hP : 0 ≤ P) (r : ℕ) (hr : 0 < r) : HasMissingApproximants r (radial G) := by
  apply missing_approximants_of_perturbations
  intro a ha
  obtain ⟨Q,hQ,obstruct⟩ := radial_obstruction_from base hP r hr
  obtain ⟨T,hT,hT',E,hE,fork⟩ := uniform_fork_all_ranks (P+Q) (add_nonneg hP hQ)
  obtain ⟨F,hF,hn⟩ := obstruct T hT hT' a ha
  have full := base.add hF
  have hc := full.continuous_radial (add_nonneg hP hQ)
  refine ⟨_,hc,full.closed,?_,excludes_fine_walks_of_no_chain hc (hT'.trans (by norm_num))
    hE (div_nonneg (by norm_num) omega_pos.le) (fork full r) hn⟩
  intro t ht
  have he : radial (fun x => G x+F x) t - radial G t = F t • circle t := by
    unfold radial; module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hF.nonneg t ht)]
  exact (mul_le_mul_of_nonneg_left (circle_bound t) (hF.nonneg t ht)).trans
    (by simpa using hF.bounded t ht)

end WellNestedWordProblem.MCFG.FiniteRank
