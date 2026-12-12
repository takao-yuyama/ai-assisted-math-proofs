import RationalSeriesSupports.Coding
import RationalSeriesSupports.Linear
import RationalSeriesSupports.Nonlinear
import RationalSeriesSupports.RealWitness
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

namespace RationalSeriesSupports

open LinearMap.GeneralLinearGroup

/-- The shift and the integral Laurent polynomial lamps obstruct faithful rational linearity. -/
theorem Affine.not_hasFaithfulRatRepresentation : ¬ HasFaithfulRatRepresentation Affine.group := by
  rintro ⟨W, hAdd, hModule, hFinite, ρ, hρ⟩
  let F := (generalLinearEquiv ℚ W).symm
  let σ := (ρ Affine.shiftGenerator).conjAlgEquiv ℚ
  let μ : Affine.group →* (Module.End ℚ W)ˣ := F.toMonoidHom.comp ρ
  let f : LaurentPolynomial ℤ →+ Additive (Module.End ℚ W)ˣ :=
    μ.toAdditive.comp Affine.lampEmbedding
  have hshift (p : LaurentPolynomial ℤ) :
      σ ((f p).toMul : Module.End ℚ W) =
        ((f (LaurentPolynomial.T 1 * p)).toMul : Module.End ℚ W) := by
    have h := congrArg (fun a : Affine.group => (μ a : Module.End ℚ W))
      (Affine.shiftGenerator_conj_lamp p)
    simp only [map_mul, map_inv] at h
    change ((μ Affine.shiftGenerator * μ (Affine.lampEmbedding p).toMul *
        (μ Affine.shiftGenerator)⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) = _
    exact h
  apply not_injective_of_laurent_shift f σ hshift
  intro p q hpq
  exact Affine.lampEmbedding_injective (hρ (F.injective hpq))

/-- Passing from rational to real coefficients strictly enlarges the support family
on the binary alphabet. -/
theorem rationalSupports_rat_ssubset_real :
    {support S | (S : FreeMonoid Bool → ℚ) (_ : IsRational S)} ⊂
      {support S | (S : FreeMonoid Bool → ℝ) (_ : IsRational S)} := by
  simp only [exists_prop]
  obtain ⟨S, hS, he⟩ := exists_real_coword_support
  refine strictBinarySupportInclusion_of_notMem_rationalSupports hS ?_
  rintro ⟨Q, hQ, hQS⟩
  obtain ⟨n, μ, l, v, hm⟩ := hQ.exists_linearRepresentation
  apply Affine.not_hasFaithfulRatRepresentation
  refine hasFaithfulRatRepresentation_of_matrix_coeff Affine.wordEvaluation
    Affine.wordEvaluation_surjective μ l v (fun w => ?_)
  have heq : (Q w ≠ 0) = (S w ≠ 0) := congrArg (· w) hQS
  rw [← hm w, ← he w]
  simpa only [not_not] using not_congr (Iff.of_eq heq)

end RationalSeriesSupports
