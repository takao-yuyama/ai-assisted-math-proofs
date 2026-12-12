import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Positive measure on a closed nowhere dense subset of an interval

A finite family of continuous endpoints admits a common interval on which the mass of this
set below each endpoint is constant.
-/

namespace Edt0lWordProblem

open Set MeasureTheory Filter
open scoped Topology
open scoped ENNReal

/-- The volume of the part of K at or below x. -/
noncomputable def cumulativeVolume (K : Set ℝ) (x : ℝ) : ℝ :=
  volume.real (K ∩ Iic x)

theorem monotone_cumulativeVolume {K : Set ℝ} (hfin : volume K ≠ ∞) :
    Monotone (cumulativeVolume K) := by
  intro x y hxy
  exact measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy))
    (measure_ne_top_of_subset inter_subset_left hfin)

theorem cumulativeVolume_sub {K : Set ℝ} (hK : MeasurableSet K) (hfin : volume K ≠ ∞)
    {x y : ℝ} (hxy : x ≤ y) :
    cumulativeVolume K y - cumulativeVolume K x = volume.real (K ∩ Ioc x y) := by
  have hs : K ∩ Iic x ⊆ K ∩ Iic y := inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)
  have he : (K ∩ Iic y) \ (K ∩ Iic x) = K ∩ Ioc x y := by
    ext t
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨⟨ht, hy⟩, hnot⟩
      exact ⟨ht, lt_of_not_ge (fun hx => hnot ⟨ht, hx⟩), hy⟩
    · rintro ⟨ht, hx, hy⟩
      exact ⟨⟨ht, hy⟩, fun h => not_le_of_gt hx h.2⟩
  rw [← he, measureReal_sdiff hs (hK.inter measurableSet_Iic)
    (measure_ne_top_of_subset inter_subset_left hfin)]
  rfl

/-- Cumulative volume is 1-Lipschitz. -/
theorem lipschitzWith_cumulativeVolume {K : Set ℝ} (hK : MeasurableSet K)
    (hfin : volume K ≠ ∞) : LipschitzWith 1 (cumulativeVolume K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  have hnonneg : 0 ≤ cumulativeVolume K y - cumulativeVolume K x := by
    rw [cumulativeVolume_sub hK hfin hxy]
    exact measureReal_nonneg
  rw [dist_comm (cumulativeVolume K x), dist_comm x, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hxy),
    NNReal.coe_one, one_mul, cumulativeVolume_sub hK hfin hxy]
  exact (measureReal_mono inter_subset_right (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans_eq
    (Real.volume_real_Ioc_of_le hxy)

theorem cumulativeVolume_zero {K : Set ℝ} (hK : K ⊆ Icc 0 1) :
    cumulativeVolume K 0 = 0 := by
  have hs : K ∩ Iic (0 : ℝ) ⊆ {0} := by
    intro x hx
    exact le_antisymm hx.2 (hK hx.1).1
  have h := measureReal_mono (μ := volume) hs (by simp)
  exact le_antisymm (by simpa [cumulativeVolume, measureReal_def] using h) measureReal_nonneg

theorem cumulativeVolume_one {K : Set ℝ} (hK : K ⊆ Icc 0 1) :
    cumulativeVolume K 1 = volume.real K := by
  rw [cumulativeVolume, inter_eq_left.mpr (hK.trans Icc_subset_Iic_self)]

/-- A closed nowhere dense subset of the unit interval has volume one half. -/
theorem exists_closed_nowhereDense_volume_half :
    ∃ K : Set ℝ, IsClosed K ∧ IsNowhereDense K ∧ K ⊆ Icc 0 1 ∧ volume.real K = 1 / 2 := by
  let R : Set ℝ := Set.range (fun r : ℚ => (r : ℝ))
  have hd : Dense R := Rat.denseRange_cast
  have hn : volume R = 0 := (Set.countable_range _).measure_zero volume
  obtain ⟨U, hRU, hU, hvol⟩ := R.exists_isOpen_lt_of_lt (μ := volume)
    (ENNReal.ofReal (1 / 2)) (by simp [hn])
  have hdU : Dense U := hd.mono hRU
  have hUfin : volume U ≠ ∞ := ne_top_of_lt hvol
  have hUr : volume.real U < 1 / 2 := by
    have h := (ENNReal.toReal_lt_toReal hUfin ENNReal.ofReal_ne_top).mpr hvol
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h
  let S : Set ℝ := Icc 0 1 \ U
  have hSc : IsClosed S := isClosed_Icc.sdiff hU
  have hSsub : S ⊆ Icc 0 1 := sdiff_subset
  have hSnd : IsNowhereDense S := IsNowhereDense.mono (sdiff_subset_compl _ _)
    ((isClosed_isNowhereDense_iff_compl (s := Uᶜ)).mpr ⟨by simpa using hU, by simpa using hdU⟩).2
  have hIccfin : volume (Icc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hvolS : 1 / 2 < volume.real S := by
    have hsum := measureReal_inter_add_sdiff (μ := volume) (s := Icc (0 : ℝ) 1)
      hU.measurableSet hIccfin
    have hle := measureReal_mono (μ := volume) (s₁ := Icc (0 : ℝ) 1 ∩ U)
      inter_subset_right hUfin
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hsum
    change volume.real (Icc (0 : ℝ) 1 ∩ U) + volume.real S = 1 - 0 at hsum
    linarith
  have hcontinuous := (lipschitzWith_cumulativeVolume hSc.measurableSet
    (measure_ne_top_of_subset hSsub hIccfin)).continuous
  have hmem : (1 / 2 : ℝ) ∈ Icc (cumulativeVolume S 0) (cumulativeVolume S 1) := by
    rw [cumulativeVolume_zero hSsub, cumulativeVolume_one hSsub]
    exact ⟨by norm_num, hvolS.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcontinuous.continuousOn hmem
  exact ⟨S ∩ Iic t, hSc.inter isClosed_Iic, IsNowhereDense.mono inter_subset_left hSnd,
    inter_subset_left.trans hSsub, ht⟩

private theorem constant_below_of_avoids {K : Set ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (havoid : MapsTo f (Ioo a b) Kᶜ)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    K ∩ Iic (f x) = K ∩ Iic (f y) := by
  have hs := (isPreconnected_Ioo.image f hf).ordConnected
  have incl {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
      K ∩ Iic (f x) ⊆ K ∩ Iic (f y) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change z ≤ f y
    by_contra! h
    have himg := hs.out (mem_image_of_mem f hy) (mem_image_of_mem f hx)
      (show z ∈ Icc (f y) (f x) from ⟨h.le, hz.2⟩)
    obtain ⟨u, hu, rfl⟩ := himg
    exact (havoid hu) hz.1
  exact Subset.antisymm (incl hx hy) (incl hy hx)

private theorem exists_Ioo_constant_below {K : Set ℝ} (hK : IsClosed K)
    (hn : IsNowhereDense K) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, K ∩ Iic (f x) = K ∩ Iic (f y) := by
  by_cases hc : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y
  · exact ⟨a, b, hab, Subset.rfl, fun x hx y hy => by rw [hc x hx y hy]⟩
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hd : Dense Kᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨hK, hn⟩).2
  obtain ⟨z, hz, hbetween⟩ := hd.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (min_lt_max.mpr hxy))
  have hpre := (isPreconnected_Ioo.image f hf).ordConnected
  have hmem : z ∈ f '' Ioo a b := by
    rcases le_total (f x) (f y) with h | h
    · rw [min_eq_left h, max_eq_right h] at hbetween
      exact hpre.out (mem_image_of_mem f hx) (mem_image_of_mem f hy)
        (show z ∈ Icc (f x) (f y) from ⟨hbetween.1.le, hbetween.2.le⟩)
    · rw [min_eq_right h, max_eq_left h] at hbetween
      exact hpre.out (mem_image_of_mem f hy) (mem_image_of_mem f hx)
        (show z ∈ Icc (f y) (f x) from ⟨hbetween.1.le, hbetween.2.le⟩)
  obtain ⟨t, ht, rfl⟩ := hmem
  have hat := (hf t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hV : f ⁻¹' Kᶜ ∩ Ioo a b ∈ 𝓝 t :=
    inter_mem (hat.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hz)) (isOpen_Ioo.mem_nhds ht)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hV
  have hg : Ioo (t - ε) (t + ε) ⊆ f ⁻¹' Kᶜ ∩ Ioo a b := by
    intro u hu
    apply hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨t - ε, t + ε, by linarith, hg.trans inter_subset_right, ?_⟩
  intro u hu v hv
  exact constant_below_of_avoids (hf.mono (hg.trans inter_subset_right))
    (fun _ hp => (hg hp).1) hu hv

/-- For finitely many continuous endpoints on a nonempty open interval, some nonempty
subinterval has all sections below those endpoints constant. -/
theorem exists_Ioo_forall_constant_below {ι : Type*} [Finite ι] {K : Set ℝ}
    (hK : IsClosed K) (hn : IsNowhereDense K) {a b : ℝ} (hab : a < b) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Ioo a b)) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ i, ∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, K ∩ Iic (f i x) = K ∩ Iic (f i y) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmain (s : Finset ι) :
      ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧
        ∀ i ∈ s, ∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, K ∩ Iic (f i x) = K ∩ Iic (f i y) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a, b, hab, Subset.rfl, by simp⟩
    | insert i s his ih =>
      obtain ⟨c, d, hcd, hs, hc⟩ := ih
      obtain ⟨e, g, heg, hs', hc'⟩ := exists_Ioo_constant_below hK hn hcd ((hf i).mono hs)
      refine ⟨e, g, heg, hs'.trans hs, ?_⟩
      intro j hj x hx y hy
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hc' x hx y hy
      · exact hc j hj x (hs' hx) y (hs' hy)
  obtain ⟨c, d, hcd, hs, hc⟩ := hmain Finset.univ
  exact ⟨c, d, hcd, hs, fun i => hc i (Finset.mem_univ _)⟩

/-- On the same subinterval, all cumulative volumes at the endpoints are constant. -/
theorem exists_Ioo_forall_constant_cumulativeVolume {ι : Type*} [Finite ι] {K : Set ℝ}
    (hK : IsClosed K) (hn : IsNowhereDense K) {a b : ℝ} (hab : a < b) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Ioo a b)) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ i, ∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, cumulativeVolume K (f i x) = cumulativeVolume K (f i y) := by
  obtain ⟨c, d, hcd, hs, hc⟩ := exists_Ioo_forall_constant_below hK hn hab f hf
  exact ⟨c, d, hcd, hs, fun i x hx y hy => congrArg volume.real (hc i x hx y hy)⟩

end Edt0lWordProblem
