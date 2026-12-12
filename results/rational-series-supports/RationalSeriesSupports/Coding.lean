import RationalSeriesSupports.Base

namespace RationalSeriesSupports

/-- The two-bit code for the four-letter alphabet. -/
def binaryCode : FreeMonoid (Bool × Bool) →* FreeMonoid Bool :=
  FreeMonoid.lift fun (a, b) => FreeMonoid.of a * FreeMonoid.of b

theorem IsRational.comp {A B K : Type} [Field K] {S : FreeMonoid B → K}
    (h : IsRational S) (e : FreeMonoid A →* FreeMonoid B) :
    IsRational (S ∘ e) := by
  obtain ⟨n, m, l, v, hm⟩ := h
  exact ⟨n, m.comp e, l, v, fun w => hm (e w)⟩

private def digit {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (m : FreeMonoid (Bool × Bool) →* Module.End K V) (b : Bool) : Module.End K (V × V × V) :=
  let ready : (V × V × V) →ₗ[K] V := LinearMap.fst K V (V × V)
  let waiting : (V × V × V) →ₗ[K] V × V := LinearMap.snd K V (V × V)
  let afterPair :=
    (m (FreeMonoid.of (b, false))).comp ((LinearMap.fst K V V).comp waiting) +
    (m (FreeMonoid.of (b, true))).comp ((LinearMap.snd K V V).comp waiting)
  afterPair.prod ((if b then 0 else ready).prod (if b then ready else 0))

private theorem decode_encode {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (m : FreeMonoid (Bool × Bool) →* Module.End K V) (w : FreeMonoid (Bool × Bool)) (v : V) :
    FreeMonoid.lift (digit m) (binaryCode w) (v, 0, 0) = (m w v, 0, 0) := by
  induction w using FreeMonoid.inductionOn generalizing v with
  | one => simp
  | of a =>
    rcases a with ⟨b, c⟩
    cases c <;> cases b <;> simp [binaryCode, digit, Module.End.mul_apply]
  | mul x y hx hy =>
    simp only [map_mul, Module.End.mul_apply, hy, hx]

/-- A real or rational realization on four letters extends to a series on the binary code. -/
theorem IsRational.exists_binary_extension {K : Type} [Field K] {S : FreeMonoid (Bool × Bool) → K}
    (h : IsRational S) : ∃ F : FreeMonoid Bool → K, IsRational F ∧ F ∘ binaryCode = S := by
  obtain ⟨n, m, l, v, hm⟩ := h.exists_linearRepresentation
  let f := FreeMonoid.lift (digit m)
  let out := l.comp (LinearMap.fst K (Fin n → K) ((Fin n → K) × (Fin n → K)))
  refine ⟨fun w => out (f w (v, 0, 0)), isRational_of_linearRepresentation f out (v, 0, 0), ?_⟩
  funext w
  change l (f (binaryCode w) (v, 0, 0)).1 = S w
  rw [decode_encode]
  exact (hm w).symm

theorem strictBinarySupportInclusion_of_notMem_rationalSupports {S : FreeMonoid (Bool × Bool) → ℝ}
    (h : IsRational S) (hsep : support S ∉ rationalSupports ℚ (Bool × Bool)) :
    StrictBinarySupportInclusion := by
  obtain ⟨F, hF, hcode⟩ := h.exists_binary_extension
  refine lt_of_le_of_ne (rationalSupports_rat_subset_real Bool) (fun eq => ?_)
  have hd : support F ∈ rationalSupports ℚ Bool :=
    eq ▸ (show support F ∈ rationalSupports ℝ Bool from ⟨F, hF, rfl⟩)
  obtain ⟨Q, hQ, hFQ⟩ := hd
  apply hsep
  refine ⟨Q ∘ binaryCode, hQ.comp binaryCode, Set.ext (fun w => ?_)⟩
  have he := congrArg (· (binaryCode w)) hFQ
  have he' := congrFun hcode w
  change Q (binaryCode w) ≠ 0 ↔ S w ≠ 0
  rw [← he']
  exact Iff.of_eq he

end RationalSeriesSupports
