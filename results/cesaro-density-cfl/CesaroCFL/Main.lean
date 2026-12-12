import CesaroCFL.Binary
import CesaroCFL.Erasure
import CesaroCFL.Limits

/-! A context-free language with lower Cesàro density zero and upper
Cesàro density one, on every finite alphabet with at least two letters. -/

namespace CesaroCFL

open Filter Brackets
open scoped Topology

private noncomputable def inputParam (q : ℝ) (j : ℕ) :=
  liftParam (liftParam (parameter q j))

private noncomputable def binaryParam (q : ℝ) (j : ℕ) :=
  (inputParam q j) ^ (1/9:ℝ)

private lemma inputParam_mem {q : ℝ} (hq : 0 < q ∧ q < 1) (j : ℕ) :
    0 < inputParam q j ∧ inputParam q j < 1 := by
  have h := parameter_mem hq j
  exact ⟨liftParam_pos (liftParam_pos h.1),
    (liftParam_mem (liftParam_mem ⟨h.1.le,h.2⟩)).2⟩

private lemma binaryParam_mem {q : ℝ} (hq : 0 < q ∧ q < 1) (j : ℕ) :
    0 ≤ binaryParam q j ∧ binaryParam q j < 1 := by
  have h := inputParam_mem hq j
  exact ⟨Real.rpow_nonneg h.1.le _, Real.rpow_lt_one h.1.le h.2 (by norm_num)⟩

private lemma binaryParam_pow {q : ℝ} (hq : 0 < q ∧ q < 1) (j : ℕ) :
    (binaryParam q j)^9 = inputParam q j := by
  unfold binaryParam
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inputParam_mem hq j).1.le]
  norm_num

private lemma binaryParam_tendsto {q : ℝ} (hq : 0 < q ∧ q < 1) :
    Tendsto (binaryParam q) atTop (𝓝 1) := by
  have h := liftParam_tendsto (liftParam_tendsto (parameter_tendsto hq))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
    (fun j => (binaryParam_mem hq j).2.le)
  intro j
  change inputParam q j ≤ binaryParam q j
  rw [← binaryParam_pow hq j]
  simpa using (pow_le_pow_of_le_one (binaryParam_mem hq j).1
    (binaryParam_mem hq j).2.le (show 1 ≤ 9 by decide))

private lemma binaryParam_abel_tendsto {q x : ℝ} (hq : 0 < q ∧ q < 1)
    (h : Tendsto (fun j => abelMean (proportion inputLanguage) (inputParam q j)) atTop (𝓝 x)) :
    Tendsto (fun j => abelMean (proportion binaryLanguage) (binaryParam q j)) atTop (𝓝 x) := by
  simp_rw [abelMean_binaryLanguage (binaryParam_mem hq _), binaryParam_pow hq]
  exact h

private lemma proportion_bounds {α : Type} [Fintype α] [Nonempty α]
    (L : Language α) (n : ℕ) : 0 ≤ proportion L n ∧ proportion L n ≤ 1 :=
  ⟨proportion_nonneg _ _, proportion_le_one _ _⟩

theorem frequently_cesaroMean_lt {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n in atTop, cesaroMean binaryLanguage n < c := by
  have hq : 0 < (1/5:ℝ) ∧ (1/5:ℝ) < 1 := by norm_num
  exact frequently_cesaroAverage_lt_of_tendsto_abelMean_zero (proportion_bounds binaryLanguage) (binaryParam_mem hq)
    (binaryParam_tendsto hq) (binaryParam_abel_tendsto hq tendsto_abelMean_inputLanguage_zero) hc

theorem frequently_lt_cesaroMean {c : ℝ} (hc : c < 1) :
    ∃ᶠ n in atTop, c < cesaroMean binaryLanguage n := by
  have hq : 0 < (1/9:ℝ) ∧ (1/9:ℝ) < 1 := by norm_num
  exact frequently_lt_cesaroAverage_of_tendsto_abelMean_one (proportion_bounds binaryLanguage) (binaryParam_mem hq)
    (binaryParam_tendsto hq) (binaryParam_abel_tendsto hq tendsto_abelMean_inputLanguage_one) hc

private lemma liminf_cesaroMean_eq_zero {α : Type} [Fintype α] [Nonempty α]
    (L : Language α) (hfreq : ∀ c : ℝ, 0 < c → ∃ᶠ n in atTop, cesaroMean L n < c) :
    liminf (cesaroMean L) atTop = 0 := by
  have h0 (n : ℕ) : 0 ≤ cesaroMean L n := cesaroAverage_nonneg (proportion_nonneg L) n
  have h1 (n : ℕ) : cesaroMean L n ≤ 1 := cesaroAverage_le_one (proportion_le_one L) n
  apply le_antisymm _ (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop h1)
    (Eventually.of_forall h0))
  by_contra! h
  have hf := hfreq (liminf (cesaroMean L) atTop / 2) (by linarith)
  have hp := liminf_le_of_frequently_le (hf.mono (fun _ hn => hn.le))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall h0))
  linarith

private lemma limsup_cesaroMean_eq_one {α : Type} [Fintype α] [Nonempty α]
    (L : Language α) (hfreq : ∀ c : ℝ, c < 1 → ∃ᶠ n in atTop, c < cesaroMean L n) :
    limsup (cesaroMean L) atTop = 1 := by
  have h0 (n : ℕ) : 0 ≤ cesaroMean L n := cesaroAverage_nonneg (proportion_nonneg L) n
  have h1 (n : ℕ) : cesaroMean L n ≤ 1 := cesaroAverage_le_one (proportion_le_one L) n
  apply le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_le atTop h0)
    (Eventually.of_forall h1))
  by_contra! h
  have hf := hfreq ((1 + limsup (cesaroMean L) atTop) / 2) (by linarith)
  have hp := le_limsup_of_frequently_le (hf.mono (fun _ hn => hn.le))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall h1))
  linarith

theorem liminf_cesaroMean_binaryLanguage_eq_zero : liminf (cesaroMean binaryLanguage) atTop = 0 :=
  liminf_cesaroMean_eq_zero binaryLanguage (fun _ => frequently_cesaroMean_lt)

theorem limsup_cesaroMean_binaryLanguage_eq_one : limsup (cesaroMean binaryLanguage) atTop = 1 :=
  limsup_cesaroMean_eq_one binaryLanguage (fun _ => frequently_lt_cesaroMean)

private lemma not_hasCesaroDensity_of_liminf_eq_zero_of_limsup_eq_one {α : Type} [Fintype α]
    (L : Language α) (h0 : liminf (cesaroMean L) atTop = 0) (h1 : limsup (cesaroMean L) atTop = 1) :
    ¬ HasCesaroDensity L := by
  rintro ⟨d,hd⟩
  rw [hd.liminf_eq] at h0
  rw [hd.limsup_eq] at h1
  linarith

theorem not_hasCesaroDensity_binaryLanguage : ¬ HasCesaroDensity binaryLanguage :=
  not_hasCesaroDensity_of_liminf_eq_zero_of_limsup_eq_one binaryLanguage
    liminf_cesaroMean_binaryLanguage_eq_zero limsup_cesaroMean_binaryLanguage_eq_one

/-- There exists a context-free language over a two-letter alphabet with no Cesàro density. -/
theorem exists_isContextFree_and_not_hasCesaroDensity_binary :
    ∃ L : Language Bool, L.IsContextFree ∧ ¬ HasCesaroDensity L :=
  ⟨binaryLanguage, isContextFree_binaryLanguage, not_hasCesaroDensity_binaryLanguage⟩

theorem exists_isContextFree_liminf_eq_zero_and_limsup_eq_one_binary :
    ∃ L : Language Bool, L.IsContextFree ∧
      liminf (cesaroMean L) atTop = 0 ∧ limsup (cesaroMean L) atTop = 1 :=
  ⟨binaryLanguage, isContextFree_binaryLanguage,
    liminf_cesaroMean_binaryLanguage_eq_zero, limsup_cesaroMean_binaryLanguage_eq_one⟩

/-- Every finite alphabet with at least two letters admits a CFL whose lower
and upper Cesàro densities are zero and one, respectively. -/
theorem exists_isContextFree_liminf_eq_zero_and_limsup_eq_one
    (α : Type) [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ L : Language α, L.IsContextFree ∧
      liminf (cesaroMean L) atTop = 0 ∧ limsup (cesaroMean L) atTop = 1 := by
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hα
  let : Nonempty α := ⟨a⟩
  let L := erasePreimage (binaryErasure a b) binaryLanguage
  let d : ℝ := Fintype.card α
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hα
  have lift_limit {q x : ℝ} (hq : 0 < q ∧ q < 1)
      (h : Tendsto (fun j => abelMean (proportion inputLanguage) (inputParam q j)) atTop (𝓝 x)) :
      Tendsto (fun j => abelMean (proportion L) (erasureParam d (binaryParam q j)))
        atTop (𝓝 x) := by
    simp_rw [L, d, abelMean_erasePreimage_binaryErasure binaryLanguage a b hab (binaryParam_mem hq _)]
    exact binaryParam_abel_tendsto hq h
  refine ⟨L, isContextFree_binaryLanguage.erasePreimage (binaryErasure a b),
    liminf_cesaroMean_eq_zero L ?_, limsup_cesaroMean_eq_one L ?_⟩
  · intro c hc
    have hq : 0 < (1/5:ℝ) ∧ (1/5:ℝ) < 1 := by norm_num
    exact frequently_cesaroAverage_lt_of_tendsto_abelMean_zero (proportion_bounds L)
      (fun j => erasureParam_mem hd (binaryParam_mem hq j))
      (erasureParam_tendsto hd (binaryParam_tendsto hq))
      (lift_limit hq tendsto_abelMean_inputLanguage_zero) hc
  · intro c hc
    have hq : 0 < (1/9:ℝ) ∧ (1/9:ℝ) < 1 := by norm_num
    exact frequently_lt_cesaroAverage_of_tendsto_abelMean_one (proportion_bounds L)
      (fun j => erasureParam_mem hd (binaryParam_mem hq j))
      (erasureParam_tendsto hd (binaryParam_tendsto hq))
      (lift_limit hq tendsto_abelMean_inputLanguage_one) hc

theorem exists_isContextFree_and_not_hasCesaroDensity
    (α : Type) [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ L : Language α, L.IsContextFree ∧ ¬ HasCesaroDensity L := by
  obtain ⟨L,hL,h0,h1⟩ := exists_isContextFree_liminf_eq_zero_and_limsup_eq_one α hα
  exact ⟨L,hL,not_hasCesaroDensity_of_liminf_eq_zero_of_limsup_eq_one L h0 h1⟩

end CesaroCFL
