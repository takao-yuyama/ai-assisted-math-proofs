import Mathlib.Computability.Language
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic

namespace RationalSeriesSupports

open Matrix
open scoped Matrix

/-- Rationality expressed by a finite matrix representation of a series. -/
def IsRational {A K : Type} [Field K] (S : FreeMonoid A → K) : Prop :=
  ∃ (n : ℕ) (μ : FreeMonoid A →* Matrix (Fin n) (Fin n) K)
    (l v : Fin n → K), ∀ w, S w = l ⬝ᵥ (μ w *ᵥ v)

/-- The words with a nonzero coefficient in the series. -/
def support {A K : Type} [Zero K] (S : FreeMonoid A → K) : Set (FreeMonoid A) :=
  {w | S w ≠ 0}

/-- The family of supports over the specified coefficient field. -/
def rationalSupports (K A : Type) [Field K] : Set (Set (FreeMonoid A)) :=
  {L | ∃ S : FreeMonoid A → K, IsRational S ∧ support S = L}

theorem isRational_of_linearRepresentation {A K V : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (μ : FreeMonoid A →* Module.End K V) (l : V →ₗ[K] K) (v : V) :
    IsRational (fun w => l (μ w v)) := by
  classical
  let b := Module.finBasis K V
  refine ⟨Module.finrank K V, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp μ,
    fun i => l (b i), fun i => b.repr v i, fun w => ?_⟩
  change l (μ w v) = (fun i => l (b i)) ⬝ᵥ ((LinearMap.toMatrixAlgEquiv b (μ w)) *ᵥ b.repr v)
  have h := Matrix.toLinAlgEquiv_apply b (LinearMap.toMatrixAlgEquiv b (μ w)) v
  rw [Matrix.toLinAlgEquiv_toMatrixAlgEquiv] at h
  rw [h]
  simp [dotProduct, mul_comm]

theorem IsRational.exists_linearRepresentation {A K : Type} [Field K]
    {S : FreeMonoid A → K} (h : IsRational S) :
    ∃ (n : ℕ) (μ : FreeMonoid A →* Module.End K (Fin n → K))
      (l : (Fin n → K) →ₗ[K] K) (v : Fin n → K), ∀ w, S w = l (μ w v) := by
  obtain ⟨n, μ, l, v, hS⟩ := h
  let f : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x => l ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun a x => by simp [dotProduct_smul] }
  refine ⟨n, Matrix.toLinAlgEquiv'.toMonoidHom.comp μ, f, v, fun w => ?_⟩
  simpa [f, Matrix.toLinAlgEquiv'_apply] using hS w

theorem IsRational.map {A K F : Type} [Field K] [Field F] {S : FreeMonoid A → K}
    (h : IsRational S) (f : K →+* F) : IsRational (fun w => f (S w)) := by
  obtain ⟨n, μ, l, v, hS⟩ := h
  refine ⟨n, f.mapMatrix.toMonoidHom.comp μ, f ∘ l, f ∘ v, fun w => ?_⟩
  change f (S w) = _
  rw [hS, f.map_dotProduct]
  have hf : f ∘ (μ w *ᵥ v) = (μ w).map f *ᵥ (f ∘ v) := funext (f.map_mulVec (μ w) v)
  rw [hf]
  rfl

theorem rationalSupports_subset_of_ringHom {A K F : Type} [Field K] [Field F] (f : K →+* F) :
    rationalSupports K A ⊆ rationalSupports F A := by
  rintro L ⟨S, h, rfl⟩
  exact ⟨fun w => f (S w), h.map f, Set.ext fun w => by simp [support, map_eq_zero_iff _ f.injective]⟩

theorem rationalSupports_rat_subset_real (A : Type) : rationalSupports ℚ A ⊆ rationalSupports ℝ A :=
  rationalSupports_subset_of_ringHom (Rat.castHom ℝ)

/-- Strict field dependence on the binary free monoid. -/
def StrictBinarySupportInclusion : Prop := rationalSupports ℚ Bool ⊂ rationalSupports ℝ Bool

end RationalSeriesSupports
