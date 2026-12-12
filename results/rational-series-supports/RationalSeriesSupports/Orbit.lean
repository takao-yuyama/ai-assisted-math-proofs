import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A faithful representation from an orbit of lines

The operators moving the lines only have to realize left multiplication on the
labels. Their defects of multiplicativity are diagonal on the family of lines.
Conjugation on the commutant of these diagonal operators removes the defects.
-/

noncomputable section
namespace RationalSeriesSupports
open Module Submodule

/-- Existence of a faithful finite-dimensional rational representation. -/
def HasFaithfulRatRepresentation (G : Type) [Group G] : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (_ : FiniteDimensional ℚ W)
    (ρ : G →* (W ≃ₗ[ℚ] W)), Function.Injective ρ

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]

private def commutant (x : G → V) : Submodule ℚ (End ℚ V) where
  carrier := {p | ∀ D : End ℚ V, (∀ k, ∃ c : ℚ, D (x k) = c • x k) →
    ∀ v, D (p v) = p (D v)}
  zero_mem' := by intro D _ v; simp
  add_mem' := by
    intro p q hp hq D hD v
    simp only [LinearMap.add_apply, map_add, hp D hD, hq D hD]
  smul_mem' := by
    intro a p hp D hD v
    simp only [LinearMap.smul_apply, map_smul, hp D hD]

/-- A projection onto the line of the identity, built with a basis of orbit vectors. -/
private lemma exists_projection (x : G → V) (hx : x 1 ≠ 0)
    (hs : span ℚ (Set.range x) = ⊤) :
    ∃ p : commutant x, p.val (x 1) = x 1 ∧ ∀ v, ∃ c : ℚ, p.val v = c • x 1 := by
  classical
  have hl : LinearIndepOn ℚ id {x 1} := LinearIndepOn.singleton hx
  have hi : {x 1} ⊆ Set.range x := Set.singleton_subset_iff.mpr ⟨1, rfl⟩
  let b := Basis.extendLe hl hi hs.ge
  obtain ⟨i, hi'⟩ : x 1 ∈ Set.range b :=
    Basis.subset_extendLe hl hi hs.ge (Set.mem_singleton _)
  let p := (b.coord i).smulRight (b i)
  have hp : p ∈ commutant x := by
    intro D hD
    suffices D.comp p = p.comp D from fun v => LinearMap.congr_fun this v
    apply b.ext
    intro j
    obtain ⟨g, hg⟩ : b j ∈ Set.range x :=
      Basis.extendLe_subset hl hi hs.ge (Set.mem_range_self j)
    obtain ⟨c, hc⟩ := hD g
    rw [hg] at hc
    simp only [LinearMap.comp_apply, hc, map_smul]
    by_cases hji : j = i
    · subst j
      simp [p, Basis.coord_apply, hc]
    · simp [p, Basis.coord_apply, Ne.symm hji]
  exact ⟨⟨p, hp⟩, by rw [← hi']; simp [p, Basis.coord_apply],
    fun v => ⟨b.coord i v, congrArg ((b.coord i v) • ·) hi'⟩⟩

variable [FiniteDimensional ℚ V]

private lemma hasFaithfulRatRepresentation_of_spanning_lines (x : G → V) (T : G → V ≃ₗ[ℚ] V)
    (hx : ∀ k, x k ≠ 0) (hs : span ℚ (Set.range x) = ⊤)
    (ha : ∀ g k, ∃ c : ℚ, T g (x k) = c • x (g * k))
    (hsep : ∀ g (c : ℚ), T g (x 1) = c • x 1 → g = 1) : HasFaithfulRatRepresentation G := by
  have hclosure (g : G) (p : End ℚ V) (hp : p ∈ commutant x) :
      (T g).conj p ∈ commutant x := by
    intro D hD v
    let E := (T g).symm.conj D
    have hE (k : G) : ∃ c : ℚ, E (x k) = c • x k := by
      obtain ⟨a, ha'⟩ := ha g k
      obtain ⟨c, hc⟩ := hD (g * k)
      refine ⟨c, (T g).injective ?_⟩
      simp only [E, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply, map_smul, ha', hc]
      exact smul_comm _ _ _
    have hh := congrArg (T g) (hp E hE ((T g).symm v))
    simpa only [E, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply] using hh
  let C := commutant x
  let R (g : G) : C ≃ₗ[ℚ] C :=
    LinearEquiv.ofInjectiveEndo ((T g).conj.toLinearMap.restrict (hclosure g))
      (fun _ _ e => Subtype.ext ((T g).conj.injective (congrArg Subtype.val e)))
  have hmul (g h : G) : R (g * h) = R g * R h := by
    let D := (T (g * h)).symm.toLinearMap.comp
      ((T g).toLinearMap.comp (T h).toLinearMap)
    have hD (k : G) : ∃ c : ℚ, D (x k) = c • x k := by
      obtain ⟨a, ha'⟩ := ha h k
      obtain ⟨b, hb⟩ := ha g (h * k)
      obtain ⟨d, hd⟩ := ha (g * h) k
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hx k ((T (g * h)).injective (by rw [hd, zero_smul, map_zero]))
      refine ⟨a * b / d, (T (g * h)).injective ?_⟩
      change T (g*h) ((T (g*h)).symm (T g (T h (x k)))) = _
      rw [LinearEquiv.apply_symm_apply, ha', map_smul, hb, map_smul, hd, mul_assoc,
        smul_smul, smul_smul, div_mul_cancel₀ _ hd0]
    apply LinearEquiv.ext
    intro p
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change (T (g*h)).conj p.val v = (T g).conj ((T h).conj p.val) v
    have he := congrArg (T (g*h)) (p.property D hD ((T h).symm ((T g).symm v)))
    simpa only [D, LinearEquiv.conj_apply_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he.symm
  let ρ := MonoidHom.mk' R hmul
  refine ⟨C, inferInstance, inferInstance, inferInstance, ρ,
    (injective_iff_map_eq_one ρ).mpr ?_⟩
  intro g hg
  obtain ⟨p, hp, hp'⟩ := exists_projection x (hx 1) hs
  obtain ⟨c, hc⟩ := hp' (T g (x 1))
  apply hsep g c
  have e : (T g).conj p.val = p.val :=
    congrArg Subtype.val (show R g p = p from DFunLike.congr_fun hg p)
  rw [← hc, ← e, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hp]

/-- A family of nonzero vectors whose lines are permuted by left multiplication
and whose identity line has trivial stabilizer yields a faithful representation. -/
theorem hasFaithfulRatRepresentation_of_lines (x : G → V) (T : G → V ≃ₗ[ℚ] V)
    (hx : ∀ k, x k ≠ 0)
    (ha : ∀ g k, ∃ c : ℚ, T g (x k) = c • x (g * k))
    (hsep : ∀ g (c : ℚ), T g (x 1) = c • x 1 → g = 1) : HasFaithfulRatRepresentation G := by
  let U := span ℚ (Set.range x)
  have hmem (k : G) : x k ∈ U := subset_span (Set.mem_range_self k)
  have hcl (g : G) : ∀ v ∈ U, T g v ∈ U := by
    suffices U ≤ U.comap (T g).toLinearMap from fun _ hv => this hv
    apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    change T g (x k) ∈ U
    obtain ⟨c, hc⟩ := ha g k
    rw [hc]
    exact U.smul_mem _ (hmem _)
  let y (k : G) : U := ⟨x k, hmem k⟩
  let S (g : G) : U ≃ₗ[ℚ] U :=
    LinearEquiv.ofInjectiveEndo ((T g).toLinearMap.restrict (hcl g))
      (fun _ _ e => Subtype.ext ((T g).injective (congrArg Subtype.val e)))
  refine hasFaithfulRatRepresentation_of_spanning_lines y S
    (fun k e => hx k (congrArg Subtype.val e))
    ((U.span_range_subtype_eq_top_iff hmem).mpr rfl) ?_ ?_
  · intro g k
    obtain ⟨c, hc⟩ := ha g k
    exact ⟨c, Subtype.ext hc⟩
  · exact fun g c e => hsep g c (congrArg Subtype.val e)

end RationalSeriesSupports
