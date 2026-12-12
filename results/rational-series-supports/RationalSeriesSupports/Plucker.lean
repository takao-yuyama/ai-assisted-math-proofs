import RationalSeriesSupports.Orbit
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Passing from subspaces to lines

The image of the top exterior power of a subspace determines the subspace.
We check this directly by projecting away a single vector.
-/

noncomputable section
namespace RationalSeriesSupports
open Module Submodule

variable {V Y : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Y] [Module ℚ Y]

private lemma exteriorPower_map_eq_zero_of_not_injective (f : V →ₗ[ℚ] Y) {n : ℕ}
    (hn : finrank ℚ V = n) (hf : ¬Function.Injective f) : exteriorPower.map n f = 0 := by
  have hk : finrank ℚ (LinearMap.ker f) ≠ 0 :=
    fun h => hf (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have hr : finrank ℚ (LinearMap.range f) < n := by
    have h := f.finrank_range_add_finrank_ker
    omega
  have hz : finrank ℚ (⋀[ℚ]^n (LinearMap.range f)) = 0 := by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hr]
  have he : exteriorPower.map n f = exteriorPower.map n (LinearMap.range f).subtype ∘ₗ
      exteriorPower.map n f.rangeRestrict := by
    rw [← exteriorPower.map_comp]
    rfl
  apply LinearMap.ext
  intro x
  rw [he, LinearMap.comp_apply, finrank_zero_iff_forall_zero.mp hz (exteriorPower.map n f.rangeRestrict x), map_zero]
  rfl

private def plucker (n : ℕ) (U : Submodule ℚ V) : Submodule ℚ (⋀[ℚ]^n V) :=
  LinearMap.range (exteriorPower.map n U.subtype)

private lemma finrank_plucker {n : ℕ} (U : Submodule ℚ V) (hn : finrank ℚ U = n) :
    finrank ℚ (plucker n U) = 1 := by
  unfold plucker
  rw [LinearMap.finrank_range_of_inj (exteriorPower.map_injective_field U.injective_subtype),
    exteriorPower.finrank_eq, hn, Nat.choose_self]

omit [FiniteDimensional ℚ V] in
private lemma exteriorPower_map_mem_plucker {n : ℕ} (U W : Submodule ℚ V)
    (A : V →ₗ[ℚ] V) (h : ∀ x ∈ U, A x ∈ W) :
    ∀ z ∈ plucker n U, exteriorPower.map n A z ∈ plucker n W := by
  rintro _ ⟨z, rfl⟩
  refine ⟨exteriorPower.map n (A.restrict h) z, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
    ← exteriorPower.map_comp]
  rfl

private lemma le_of_plucker_le {n : ℕ} (U W : Submodule ℚ V) (hn : finrank ℚ U = n)
    (h : plucker n U ≤ plucker n W) : U ≤ W := by
  intro v hv
  by_contra hnot
  let q := (ℚ ∙ v).mkQ
  have hq : Function.Injective (q.comp W.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨a, ha⟩ := mem_span_singleton.mp ((Quotient.mk_eq_zero (ℚ ∙ v)).mp
      (show q w.val = 0 from hw))
    by_cases h0 : a = 0
    · exact Subtype.ext (ha.symm.trans (by rw [h0, zero_smul]; rfl))
    · exact False.elim (hnot ((W.smul_mem_iff h0).mp (ha.symm ▸ w.property)))
  have hq' : ¬Function.Injective (q.comp U.subtype) := by
    intro hinj
    have h0 : (⟨v, hv⟩ : U) = 0 := by
      apply hinj
      rw [map_zero]
      exact (Quotient.mk_eq_zero (ℚ ∙ v)).mpr (mem_span_singleton_self _)
    have hv0 : v = 0 := congrArg Subtype.val h0
    exact hnot (hv0.symm ▸ W.zero_mem)
  obtain ⟨z, hz, hz0⟩ := (plucker n U).exists_mem_ne_zero_of_ne_bot
    (Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_plucker U hn)).ne_bot
  obtain ⟨w, hw⟩ := h hz
  obtain ⟨u, hu⟩ := hz
  have hw0 : w = 0 := by
    apply exteriorPower.map_injective_field (n := n) hq
    rw [map_zero, exteriorPower.map_comp, LinearMap.comp_apply, hw, ← hu,
      ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      exteriorPower_map_eq_zero_of_not_injective _ hn hq']
    rfl
  exact hz0 (hw.symm.trans (by rw [hw0, map_zero]))

/-- A family of subspaces moved by left translation, with distinct identity
subspace, suffices for linearity. -/
theorem hasFaithfulRatRepresentation_of_subspaces {G : Type} [Group G] (U : G → Submodule ℚ V)
    (T : G → V ≃ₗ[ℚ] V)
    (ha : ∀ g k v, v ∈ U k → T g v ∈ U (g * k))
    (hsep : ∀ g, U g ≤ U 1 → g = 1) : HasFaithfulRatRepresentation G := by
  let n := finrank ℚ (U 1)
  have hle (g k : G) : finrank ℚ (U k) ≤ finrank ℚ (U (g * k)) := by
    rw [← (T g).finrank_map_eq (U k)]
    apply Submodule.finrank_mono
    rintro _ ⟨v, hv, rfl⟩
    exact ha g k v hv
  have hdim (k : G) : finrank ℚ (U k) = n := by
    apply le_antisymm
    · have h := hle k⁻¹ k
      rw [inv_mul_cancel] at h
      exact h
    · have h := hle k 1
      rw [mul_one] at h
      exact h
  let L (k : G) := plucker n (U k)
  have hL (k : G) : finrank ℚ (L k) = 1 := finrank_plucker (U k) (hdim k)
  have hex (k : G) : ∃ v ∈ L k, v ≠ 0 :=
    (L k).exists_mem_ne_zero_of_ne_bot (Submodule.isAtom_iff_finrank_eq_one.mpr (hL k)).ne_bot
  choose x hx hx0 using hex
  have hspan (k : G) : L k = ℚ ∙ x k :=
    eq_span_singleton_of_mem_of_finrank_eq_one (hL k) (hx k) (hx0 k)
  let S (g : G) := LinearEquiv.ofInjectiveEndo (exteriorPower.map n (T g).toLinearMap)
    (exteriorPower.map_injective_field (T g).injective)
  have hact (g k : G) : S g (x k) ∈ L (g * k) :=
    exteriorPower_map_mem_plucker (U k) (U (g*k)) (T g).toLinearMap (ha g k) _ (hx k)
  apply hasFaithfulRatRepresentation_of_lines x S hx0
  · intro g k
    have hm := hact g k
    rw [hspan] at hm
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
    exact ⟨c, hc.symm⟩
  · intro g c hc
    apply hsep
    apply le_of_plucker_le _ _ (hdim g)
    have hm := hact g 1
    rw [mul_one] at hm
    have h0 : S g (x 1) ≠ 0 := fun e => hx0 1 ((S g).injective (e.trans (map_zero _).symm))
    change L g ≤ L 1
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (hL g) hm h0,
      span_le, Set.singleton_subset_iff, hc]
    exact (L 1).smul_mem c (hx 1)

end RationalSeriesSupports
