import RationalSeriesSupports.Affine
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace RationalSeriesSupports

open LaurentPolynomial
open scoped Matrix Polynomial

private theorem exists_transcendental_real : ∃ x : ℝ, Transcendental ℤ x := by
  rw [← Algebra.transcendental_def, Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have hc := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℝ
  exact (not_le_of_gt (Cardinal.aleph0_lt_mk (α := ℝ)))
    (hc.trans (max_le Cardinal.mk_le_aleph0 le_rfl))

private theorem exists_injective_ringHom_of_transcendental {x : ℝ} (h : Transcendental ℤ x) :
    ∃ f : LaurentPolynomial ℤ →+* ℝ, Function.Injective f := by
  have hn : x ≠ 0 := by
    intro he
    have hx : Polynomial.aeval x (Polynomial.X : ℤ[X]) = 0 := by simpa using he
    exact Polynomial.X_ne_zero ((transcendental_iff.mp h) _ hx)
  let u : ℝˣ := Units.mk0 x hn
  let f := LaurentPolynomial.eval₂ (algebraMap ℤ ℝ) u
  have kernel (g : LaurentPolynomial ℤ) (hg : f g = 0) : g = 0 := by
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow g
    have heval : f (Polynomial.toLaurent p) = Polynomial.aeval x p :=
      LaurentPolynomial.eval₂_toLaurent (algebraMap ℤ ℝ) u p
    have hz : Polynomial.aeval x p = 0 := by
      rw [← heval, hp, map_mul, hg, zero_mul]
    have hzero : p = 0 := transcendental_iff.mp h p hz
    rw [hzero, map_zero] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_right (isUnit_T (n : ℤ)).ne_zero
  exact ⟨f, fun a b he => sub_eq_zero.mp (kernel (a - b) (by rw [map_sub, he, sub_self]))⟩

/-- A two-dimensional real representation, with each lamp offset scaled by two. -/
noncomputable def Affine.toMatrix (f : LaurentPolynomial ℤ →+* ℝ) :
    Affine →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun a := !![f (T a.exponent), 2 * f a.offset; 0, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    have h : f (T (a.exponent + b.exponent)) = f (T a.exponent) * f (T b.exponent) := by
      rw [T_add, map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [h, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

private theorem Affine.coeff_eq_zero_iff (f : LaurentPolynomial ℤ →+* ℝ)
    (hf : Function.Injective f) (a : Affine) :
    ![1, -1] ⬝ᵥ (a.toMatrix f *ᵥ ![1, 1]) = 0 ↔ a = 1 := by
  have hv : ![1, -1] ⬝ᵥ (a.toMatrix f *ᵥ ![1, 1]) =
      f (T a.exponent + (a.offset + a.offset)) - 1 := by
    simp [Affine.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hv, sub_eq_zero, ← map_one f, hf.eq_iff]
  constructor
  · intro he
    have hn : a.exponent = 0 := by
      by_contra h
      have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff a.exponent)
        (he.trans (T_zero (R := ℤ)).symm)
      change (T a.exponent : LaurentPolynomial ℤ).coeff a.exponent +
        (a.offset.coeff a.exponent + a.offset.coeff a.exponent) =
        (T 0 : LaurentPolynomial ℤ).coeff a.exponent at hc
      rw [T_apply, T_apply, ite_eq_left rfl, ite_eq_right (Ne.symm h)] at hc
      omega
    have hp : a.offset = 0 := by
      ext i
      have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff i) (show
          a.offset + a.offset = 0 from by simpa [hn] using he)
      change (a.offset + a.offset).coeff i = (0 : LaurentPolynomial ℤ).coeff i at hc
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hc
      change a.offset.coeff i = 0
      omega
    exact Affine.ext hn hp
  · rintro rfl
    simp

/-- The co-word problem of the fixed affine group is the support of a real rational series. -/
theorem exists_real_coword_support :
    ∃ S : FreeMonoid (Bool × Bool) → ℝ, IsRational S ∧
      ∀ w, S w = 0 ↔ Affine.wordEvaluation w = 1 := by
  obtain ⟨x, hx⟩ := exists_transcendental_real
  obtain ⟨f, hf⟩ := exists_injective_ringHom_of_transcendental hx
  let μ := (Affine.toMatrix f).comp ((Subgroup.subtype Affine.group).comp Affine.wordEvaluation)
  let S := fun w => ![1, -1] ⬝ᵥ (μ w *ᵥ ![1, 1])
  refine ⟨S, ⟨2, μ, ![1, -1], ![1, 1], fun _ => rfl⟩, fun w => ?_⟩
  rw [show S w = ![1, -1] ⬝ᵥ (Affine.toMatrix f (Affine.wordEvaluation w).val *ᵥ ![1, 1]) from rfl]
  rw [Affine.coeff_eq_zero_iff f hf]
  change (Affine.wordEvaluation w).val = (1 : Affine.group).val ↔ _
  exact Subtype.ext_iff.symm

end RationalSeriesSupports
