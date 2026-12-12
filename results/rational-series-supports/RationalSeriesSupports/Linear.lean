import RationalSeriesSupports.Plucker

/-!
# From the support of a series to a faithful representation

Compress the state space to the image of a word of minimal rank among
representatives of the identity. The compressed operators are invertible,
and permute the spans attached to the fibers of the monoid homomorphism.
-/

noncomputable section
namespace RationalSeriesSupports
open Module Submodule

variable {M G V : Type} [Monoid M] [Group G] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V]

/-- Compression to the minimal image turns every word into an automorphism,
without requiring the automorphisms to respect multiplication. -/
private lemma exists_range_linearEquiv (π : M →* G) (hp : Function.Surjective π)
    (μ : M →* End ℚ V) :
    ∃ p : M, π p = 1 ∧
      ∃ T : G → (LinearMap.range (μ p)) ≃ₗ[ℚ] (LinearMap.range (μ p)),
        ∀ g, ∃ w : M, π w = g ∧ ∀ v, (T g v).val = μ p (μ w v.val) := by
  classical
  have hex : ∃ n : ℕ, ∃ w : M, π w = 1 ∧ finrank ℚ (LinearMap.range (μ w)) = n :=
    ⟨_, 1, map_one π, rfl⟩
  obtain ⟨p, hp1, hr⟩ := Nat.find_spec hex
  let E := LinearMap.range (μ p)
  choose w hw using hp
  let A (g : G) : End ℚ E := (μ p).rangeRestrict.comp ((μ (w g)).comp E.subtype)
  have hsurj (g : G) : Function.Surjective (A g) := by
    let u := p * (w g * (p * w g⁻¹))
    have hu : π u = 1 := by simp [u, map_mul, hp1, hw]
    have he : LinearMap.range (μ u) = E := by
      apply Submodule.eq_of_le_of_finrank_le
      · unfold u
        rw [map_mul]
        exact LinearMap.range_comp_le_range _ _
      · change finrank ℚ (LinearMap.range (μ p)) ≤ _
        rw [hr]
        exact Nat.find_min' hex ⟨u, hu, rfl⟩
    intro v
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (he.symm ▸ v.property :
      v.val ∈ LinearMap.range (μ u))
    refine ⟨(μ p).rangeRestrict (μ (w g⁻¹) z), Subtype.ext ?_⟩
    simp only [u, map_mul, End.mul_apply] at hz
    exact hz
  exact ⟨p, hp1, fun g => LinearEquiv.ofInjectiveEndo (A g)
    (LinearMap.injective_iff_surjective.mpr (hsurj g)), fun g => ⟨w g, hw g, fun _ => rfl⟩⟩

/-- A scalar coefficient of a monoid representation vanishing exactly on the
identity fiber of a group quotient gives a faithful rational representation. -/
theorem hasFaithfulRatRepresentation_of_matrix_coeff (π : M →* G) (hp : Function.Surjective π)
    (μ : M →* End ℚ V) (f : V →ₗ[ℚ] ℚ) (v₀ : V)
    (hf : ∀ w, f (μ w v₀) = 0 ↔ π w = 1) : HasFaithfulRatRepresentation G := by
  obtain ⟨p, hp1, T, hT⟩ := exists_range_linearEquiv π hp μ
  let E := LinearMap.range (μ p)
  let x (w : M) : E := (μ p).rangeRestrict (μ w v₀)
  let U (g : G) := span ℚ (x '' {w | π w = g})
  have hzero (w : M) : f (x w).val = 0 ↔ π w = 1 := by
    change f (μ p (μ w v₀)) = 0 ↔ _
    simpa only [map_mul, End.mul_apply, hp1, one_mul] using hf (p * w)
  apply hasFaithfulRatRepresentation_of_subspaces U T
  · intro g k
    obtain ⟨w, hw, hA⟩ := hT g
    suffices U k ≤ (U (g*k)).comap (T g).toLinearMap from fun _ hv => this hv
    apply span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    change T g (x z) ∈ U (g*k)
    have e : T g (x z) = x (w * (p * z)) := by
      apply Subtype.ext
      rw [hA]
      simp only [x, map_mul, End.mul_apply]
      rfl
    rw [e]
    apply subset_span
    refine ⟨w * (p * z), ?_, rfl⟩
    change π z = k at hz
    change π _ = g * k
    rw [map_mul, map_mul, hp1, hw, hz, one_mul]
  · intro g hg
    have hk : U 1 ≤ LinearMap.ker (f.comp E.subtype) := by
      apply span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      exact (hzero z).mpr hz
    obtain ⟨w, hw⟩ := hp g
    have hm : x w ∈ U g := subset_span ⟨w, hw, rfl⟩
    exact hw.symm.trans ((hzero w).mp (hk (hg hm)))

/-- Variant allowing a linear functional on the whole endomorphism space. -/
theorem hasFaithfulRatRepresentation_of_linearMap (π : M →* G) (hp : Function.Surjective π)
    (μ : M →* End ℚ V) (f : End ℚ V →ₗ[ℚ] ℚ)
    (hf : ∀ w, f (μ w) = 0 ↔ π w = 1) : HasFaithfulRatRepresentation G := by
  let L := (Algebra.lmul ℚ (End ℚ V)).toMonoidHom.comp μ
  apply hasFaithfulRatRepresentation_of_matrix_coeff π hp L f 1
  intro w
  change f (μ w * 1) = 0 ↔ _
  rw [mul_one, hf]

end RationalSeriesSupports
