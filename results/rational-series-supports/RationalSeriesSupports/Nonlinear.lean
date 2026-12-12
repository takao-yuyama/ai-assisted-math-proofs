import RationalSeriesSupports.CommutingAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Tactic

/-!
# A rational nonlinearity obstruction for Laurent translations

For a commuting family of units related by a shift automorphism, reduce the algebra generated
by their images modulo its nilradical. Conjugate images have a common annihilating polynomial,
so their residue tuples take only finitely many values. A nonzero Laurent translation therefore
has image congruent to one. An integer annihilating polynomial of the shift endomorphism then
moves such a translation into successively deeper powers of the nilradical.
-/

namespace RationalSeriesSupports

open Polynomial LaurentPolynomial
open scoped nonZeroDivisors

private abbrev L := LaurentPolynomial ℤ

private def unitValue {A : Type*} [Ring A] (f : L →+ Additive Aˣ) (p : L) : A :=
  ((f p).toMul : A)

@[simp] private theorem unitValue_zero {A : Type*} [Ring A] (f : L →+ Additive Aˣ) :
    unitValue f 0 = 1 := by
  simp [unitValue]

@[simp] private theorem unitValue_add {A : Type*} [Ring A] (f : L →+ Additive Aˣ) (p q : L) :
    unitValue f (p + q) = unitValue f p * unitValue f q := by
  simp [unitValue]

private def difference {A : Type*} [Ring A] (f : L →+ Additive Aˣ) (p : L) : A :=
  unitValue f p - 1

section Commutative

variable {C : Type*} [CommRing C] [Algebra ℚ C]
variable (f : L →+ Additive Cˣ) (σ : C ≃ₐ[ℚ] C)

private noncomputable def translationsModOne (J : Ideal C) : AddSubgroup L :=
  ((Units.map (Ideal.Quotient.mk J).toMonoidHom).toAdditive.comp f).ker

omit [Algebra ℚ C] in
private theorem mem_translationsModOne (J : Ideal C) (p : L) :
    p ∈ translationsModOne f J ↔ difference f p ∈ J := by
  change (Units.map (Ideal.Quotient.mk J).toMonoidHom (f p).toMul = 1) ↔ _
  rw [← Units.val_inj]
  change Ideal.Quotient.mk J (unitValue f p) = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The difference from one is additive modulo the square of the ideal. -/
private noncomputable def differenceModSquare (J : Ideal C) :
    translationsModOne f J →+ C ⧸ J ^ 2 where
  toFun p := Ideal.Quotient.mk (J ^ 2) (difference f p)
  map_zero' := by simp [difference]
  map_add' p q := by
    let mk := Ideal.Quotient.mk (J ^ 2)
    have hp : difference f p ∈ J := (mem_translationsModOne f J p).mp p.property
    have hq : difference f q ∈ J := (mem_translationsModOne f J q).mp q.property
    have hm : mk (difference f p * difference f q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr <| by
        rw [pow_two]
        exact Ideal.mul_mem_mul hp hq
    have hcalc : difference f ((p : L) + q) =
        difference f p + difference f q + difference f p * difference f q := by
      simp only [difference, unitValue_add]
      ring
    change mk (difference f ((p : L) + q)) = _
    rw [hcalc, map_add, hm, add_zero]
    exact map_add mk _ _

private theorem apply_shift_pow
    (hshift : ∀ p, σ (unitValue f p) = unitValue f (T 1 * p))
    (n : ℕ) (p : L) :
    (σ.toLinearEquiv.toLinearMap ^ n) (difference f p) = difference f (T n * p) := by
  induction n with
  | zero => simp [Module.End.one_apply, T_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, difference, LinearEquiv.coe_coe,
      AlgEquiv.toLinearEquiv_apply, map_sub, map_one, hshift, ← mul_assoc, ← T_add]
    simp [difference, add_comm]

private theorem apply_polynomial_mod_square
    (hshift : ∀ p, σ (unitValue f p) = unitValue f (T 1 * p))
    (J : Ideal C) (hstable : ∀ x ∈ J, σ x ∈ J)
    (p : L) (hp : difference f p ∈ J) (q : ℤ[X]) :
    difference f (q.toLaurent * p) ∈ J ∧
      Ideal.Quotient.mk (J ^ 2) (difference f (q.toLaurent * p)) =
        Ideal.Quotient.mk (J ^ 2)
          ((aeval σ.toLinearEquiv.toLinearMap q : Module.End ℚ C) (difference f p)) := by
  let M := translationsModOne f J
  let D := differenceModSquare f J
  induction q using Polynomial.induction_on' with
  | add q r ihq ihr =>
    let x : M := ⟨q.toLaurent * p, (mem_translationsModOne f J _).mpr ihq.1⟩
    let y : M := ⟨r.toLaurent * p, (mem_translationsModOne f J _).mpr ihr.1⟩
    have hxy : (((q + r).toLaurent * p : L)) = ((x + y : M) : L) := by
      simp [x, y, add_mul]
    refine ⟨(mem_translationsModOne f J _).mp (hxy ▸ (x + y).property), ?_⟩
    rw [hxy, map_add (aeval _), LinearMap.add_apply, map_add]
    exact (map_add D x y).trans (congrArg₂ (· + ·) ihq.2 ihr.2)
  | monomial n z =>
    have hx : difference f (T n * p) ∈ J := by
      rw [← apply_shift_pow f σ hshift]
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hstable _ ih
    let x : M := ⟨T n * p, (mem_translationsModOne f J _).mpr hx⟩
    have hzx : ((Polynomial.monomial n z).toLaurent * p : L) = ((z • x : M) : L) := by
      have hc : LaurentPolynomial.C z = (z : L) := map_intCast LaurentPolynomial.C z
      rw [Polynomial.toLaurent_C_mul_T, mul_assoc, hc, ← zsmul_eq_mul]
      rfl
    refine ⟨(mem_translationsModOne f J _).mp (hzx ▸ (z • x).property), ?_⟩
    have hpoly : (aeval σ.toLinearEquiv.toLinearMap (Polynomial.monomial n z) :
        Module.End ℚ C) (difference f p) = z • difference f (T n * p) := by
      simp only [aeval_monomial, algebraMap_int_eq, Int.coe_castRingHom, Module.End.mul_apply]
      rw [show (z : Module.End ℚ C) = z • 1 from (zsmul_one z).symm,
        LinearMap.smul_apply, Module.End.one_apply, apply_shift_pow f σ hshift n]
    rw [hzx, hpoly, map_zsmul]
    exact map_zsmul D z x

private theorem map_nilradical_eq (σ : C ≃ₐ[ℚ] C) :
    (nilradical C).map σ.toRingEquiv.toRingHom = nilradical C := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_nilradical.mpr ((mem_nilradical.mp hx).map σ)
  · intro x hx
    have hs : σ.symm x ∈ nilradical C :=
      mem_nilradical.mpr ((mem_nilradical.mp hx).map σ.symm)
    simpa using Ideal.mem_map_of_mem σ.toRingEquiv.toRingHom hs

private theorem stable_nilradical_pow (σ : C ≃ₐ[ℚ] C) (n : ℕ) :
    ∀ x ∈ nilradical C ^ n, σ x ∈ nilradical C ^ n := by
  intro x hx
  have hx' := Ideal.mem_map_of_mem σ.toRingEquiv.toRingHom hx
  rwa [Ideal.map_pow, map_nilradical_eq] at hx'

variable [Module.Finite ℚ C]

private theorem exists_nilpotent_difference
    (hshift : ∀ p, σ (unitValue f p) = unitValue f (T 1 * p)) :
    ∃ p : L, p ≠ 0 ∧ difference f p ∈ nilradical C := by
  classical
  let _ : IsArtinianRing C := IsArtinianRing.of_finite ℚ C
  let x (n : ℕ) : C := unitValue f (T n)
  let P := (Algebra.lmul ℚ C (x 0)).charpoly
  have hmonic : P.Monic := LinearMap.charpoly_monic _
  have hx : ∀ n, P.aeval (x n) = 0 := by
    intro n
    induction n with
    | zero => exact Algebra.aeval_self_charpoly_lmul (x 0)
    | succ n ih =>
      have he : x (n + 1) = σ (x n) := by
        rw [hshift]
        simp only [x, ← T_add, Int.natCast_succ]
        congr 2
        omega
      rw [he, Polynomial.aeval_algHom_apply σ, ih, map_zero]
  let K (m : MaximalSpectrum C) := C ⧸ m.asIdeal
  let (m : MaximalSpectrum C) : Field (K m) := Ideal.Quotient.field m.asIdeal
  let R (m : MaximalSpectrum C) := {v : K m // v ∈ P.rootSet (K m)}
  let (m : MaximalSpectrum C) : Finite (R m) := P.rootSet_finite (K m)
  let v (n : ℕ) (m : MaximalSpectrum C) : R m :=
    ⟨Ideal.Quotient.mk m.asIdeal (x n), hmonic.mem_rootSet.mpr <| by
      let mk : C →ₐ[ℚ] K m := Ideal.Quotient.mkₐ ℚ m.asIdeal
      change P.aeval (mk (x n)) = 0
      rw [Polynomial.aeval_algHom_apply mk, hx, map_zero]⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite v
  have hc : Ideal.Quotient.mk (nilradical C) (x i) =
      Ideal.Quotient.mk (nilradical C) (x j) := by
    apply (IsArtinianRing.quotNilradicalEquivPi C).injective
    funext m
    have hg := congrArg (fun a : (m : MaximalSpectrum C) → R m => (a m).val) he
    change Ideal.Quotient.mk m.asIdeal (x i) = Ideal.Quotient.mk m.asIdeal (x j)
    exact hg
  refine ⟨T i - T j, ?_, ?_⟩
  · intro hz
    have hT : (T i : L) = T j := sub_eq_zero.mp hz
    have hcoeff : (T (i : ℤ) : L).coeff (i : ℤ) = (T (j : ℤ) : L).coeff (i : ℤ) :=
      congrArg (fun p : L => p.coeff (i : ℤ)) hT
    have hji : (j : ℤ) ≠ (i : ℤ) := by exact_mod_cast Ne.symm hij
    simp only [T_apply, ite_true, hji, ite_false, one_ne_zero] at hcoeff
  · let mk := Ideal.Quotient.mk (nilradical C)
    have hm : unitValue f (T i - T j) * x j = x i := by
      rw [← unitValue_add, sub_add_cancel]
    have hc' : mk (unitValue f (T i - T j)) * mk (x j) = 1 * mk (x j) := by
      rw [← map_mul, hm, one_mul]
      exact hc
    have hunit : IsUnit (mk (x j)) := (f (T j)).toMul.isUnit.map mk
    exact Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [difference, map_sub, map_one, sub_eq_zero]
      exact hunit.mul_right_cancel hc'

set_option maxHeartbeats 1000000 in
private theorem not_injective_of_commutative_shift
    (hshift : ∀ p, σ (unitValue f p) = unitValue f (T 1 * p)) :
    ¬ Function.Injective f := by
  intro hf
  let a : Module.End ℚ C := σ.toLinearEquiv.toLinearMap
  let P : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a.charpoly
  have hP : P ≠ 0 := by
    intro h
    exact (LinearMap.charpoly_monic a).ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  obtain ⟨d, _, hPd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a.charpoly
  have hzero : aeval a P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ, (show P.map (algebraMap ℤ ℚ) = d • a.charpoly from hPd),
      map_zsmul, a.aeval_self_charpoly, smul_zero]
  obtain ⟨p, hp, hpI⟩ := exists_nilpotent_difference f σ hshift
  have deep (n : ℕ) :
      difference f (P.toLaurent ^ n * p) ∈ nilradical C ^ (2 ^ n) := by
    induction n with
    | zero => simpa using hpI
    | succ n ih =>
      have h := (apply_polynomial_mod_square f σ hshift _ (stable_nilradical_pow σ _)
        _ ih P).2
      change Ideal.Quotient.mk ((nilradical C ^ (2 ^ n : ℕ)) ^ 2)
        (difference f (P.toLaurent * (P.toLaurent ^ n * p))) =
          Ideal.Quotient.mk _ ((aeval a P : Module.End ℚ C) _) at h
      rw [hzero, LinearMap.zero_apply, map_zero, ← pow_mul, ← pow_succ,
        ← mul_assoc, ← pow_succ'] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
  let _ : IsNoetherianRing C := isNoetherian_of_tower ℚ (inferInstance : IsNoetherian ℚ C)
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical C
  have hn' : (nilradical C) ^ (2 ^ n : ℕ) = ⊥ :=
    le_antisymm ((Ideal.pow_le_pow_right n.lt_two_pow_self.le).trans (le_of_eq hn)) bot_le
  have he := deep n
  rw [hn', Ideal.mem_bot, difference, sub_eq_zero] at he
  have hkill : f (P.toLaurent ^ n * p) = f 0 := by
    apply Units.ext
    change unitValue f (P.toLaurent ^ n * p) = unitValue f 0
    simpa using he
  exact (mul_ne_zero (pow_ne_zero n (Polynomial.toLaurent_ne_zero.mpr hP)) hp) (hf hkill)

end Commutative

/-- A faithful rational representation of Laurent translations cannot implement the shift
by conjugation. -/
theorem not_injective_of_laurent_shift {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    (f : LaurentPolynomial ℤ →+ Additive Aˣ) (σ : A ≃ₐ[ℚ] A)
    (hshift : ∀ p, σ ((f p).toMul : A) = ((f (LaurentPolynomial.T 1 * p)).toMul : A)) :
    ¬ Function.Injective f := by
  intro hf
  obtain ⟨C, hRing, hAlg, hFinite, g, τ, hInjective, hτ⟩ :=
    exists_commutative_shift f σ hshift hf
  let _ : CommRing C := hRing
  let _ : Algebra ℚ C := hAlg
  let _ : Module.Finite ℚ C := hFinite
  exact not_injective_of_commutative_shift g τ hτ hInjective

end RationalSeriesSupports
