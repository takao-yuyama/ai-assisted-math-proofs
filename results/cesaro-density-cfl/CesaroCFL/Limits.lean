import CesaroCFL.Acceptance

/-! Two scales for the red demand words, giving Abel limits zero and one. -/

namespace CesaroCFL

open Brackets Filter Finset
open scoped Topology

noncomputable def parameter (q : ℝ) (j : ℕ) : ℝ := 1 - q ^ demandWordLength j

lemma demandWordLength_tendsto : Tendsto demandWordLength atTop atTop :=
  tendsto_atTop_mono demandWordLength_ge tendsto_id

lemma demandWordLength_two_le (j : ℕ) : 2 ≤ demandWordLength j :=
  demandWordLength_strictMono.monotone (Nat.zero_le j)

lemma demandWordLength_succ_add (j : ℕ) : demandWordLength (j+1)+j = 2 * demandWordLength j + 1 := by
  rw [demandWordLength_eq,demandWordLength_eq,pow_succ]
  omega

lemma demandWordLength_four_mul_le (j : ℕ) : 4*j ≤ demandWordLength j := by
  have h (j : ℕ) : 3*j ≤ 2^(j+1) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      by_cases hj : j = 0
      · simp [hj]
      · omega
  have hj := h j
  rw [demandWordLength_eq]
  omega

lemma parameter_mem {q : ℝ} (hq : 0 < q ∧ q < 1) (j : ℕ) :
    0 < parameter q j ∧ parameter q j < 1 := by
  unfold parameter
  have hk : demandWordLength j ≠ 0 := by have := demandWordLength_two_le j; omega
  exact ⟨sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 hk), by linarith [pow_pos hq.1 (demandWordLength j)]⟩

lemma parameter_tendsto {q : ℝ} (hq : 0 < q ∧ q < 1) :
    Tendsto (parameter q) atTop (𝓝 1) := by
  change Tendsto (fun j => 1 - q ^ demandWordLength j) atTop (𝓝 1)
  simpa [Function.comp_def] using tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).comp demandWordLength_tendsto)

lemma liftParam_tendsto {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun j => liftParam (u j)) atTop (𝓝 1) := by
  have hc : Continuous liftParam := by
    unfold liftParam
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have hh : liftParam 1 = 1 := by norm_num [liftParam]
  rw [← hh]
  exact (hc.tendsto 1).comp h

private lemma low_score_bound (j : ℕ) :
    (1/3)*(6/5:ℝ)^demandWordLength j ≤ score (parameter (1/5) j) / (1-parameter (1/5) j) := by
  let k := demandWordLength j
  let u := parameter (1/5) j
  have hu : 0 < u ∧ u < 1 := parameter_mem (by norm_num) j
  have hd : 1-u = (1/5:ℝ)^k := by simp [u, parameter, k]
  have h24 : 24/25 ≤ u := by
    dsimp [u, parameter]
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/5:ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1) (demandWordLength_two_le j)
    norm_num at h
    linarith
  have hx : (1/2)*(1-u)^2 ≤ blueOdds u := by
    rw [blueOdds_eq hu, le_div_iff₀ hu.1]
    nlinarith [mul_le_mul_of_nonneg_right hu.2.le (sq_nonneg (1-u))]
  have hb : blueLetter u ^ k ≤ (1-u)^2 := by
    rw [hd, ← pow_mul, mul_comm k, pow_mul]
    apply pow_le_pow_left₀ (blueLetter_pos hu.1).le
    have := (liftParam_mem ⟨hu.1.le,hu.2⟩).2
    unfold blueLetter
    linarith
  have hm : 1/3 ≤ miss u k := by
    unfold miss
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg (blueOdds_pos hu)
      (pow_nonneg (blueLetter_pos hu.1).le k))]
    linarith
  have hterm : (u/4)^k * miss u k ≤ score u :=
    (score_summable hu).le_tsum j (fun i _ =>
      mul_nonneg (pow_nonneg (by linarith [hu.1]) _) (miss_bounds hu _).1)
  change _ ≤ score u / (1-u)
  calc
    _ ≤ (1/3) * (u/4/(1/5))^k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (show (6/5:ℝ) ≤ u/4/(1/5) by linarith) k)
        (by norm_num)
    _ = (u/4)^k / (1-u) * (1/3) := by rw [hd, div_pow]; ring
    _ ≤ (u/4)^k / (1-u) * miss u k :=
      mul_le_mul_of_nonneg_left hm
        (div_nonneg (pow_nonneg (by linarith [hu.1]) _) (sub_pos.mpr hu.2).le)
    _ = ((u/4)^k * miss u k) / (1-u) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hterm (sub_nonneg.mpr hu.2.le)

theorem tendsto_abelMean_inputLanguage_zero :
    Tendsto (fun j => abelMean (proportion inputLanguage)
      (liftParam (liftParam (parameter (1/5) j)))) atTop (𝓝 0) := by
  have h (j : ℕ) : 0 < parameter (1/5) j ∧ parameter (1/5) j < 1 :=
    parameter_mem (by norm_num) j
  simp_rw [abelMean_inputLanguage_eq (h _)]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono (f := fun j => (1/24:ℝ)*(6/5:ℝ)^demandWordLength j)
  · intro j
    let u := parameter (1/5) j
    have hu := h j
    have hb : 1/2 ≤ u := by
      have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/5:ℝ))
        (by norm_num : (1/5:ℝ) ≤ 1) (demandWordLength_two_le j)
      norm_num at hp
      dsimp [u, parameter]
      linarith
    have hf : 1/8 ≤ (u/2)*(1-u/2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu.2.le)]
    have hm := low_score_bound j
    change _ ≤ 1 + (u/2)*(1-u/2)*(score u/(1-u))
    have hp := mul_le_mul hf hm (by positivity)
      (le_trans (by norm_num : (0:ℝ) ≤ 1/8) hf)
    linarith
  · exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 6/5)).comp
      demandWordLength_tendsto).const_mul_atTop (by norm_num)

private lemma liftParam_ge {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : u ≤ liftParam u := by
  rw [liftParam, le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hu.1 hu.2) hu.1
  nlinarith

private lemma geometric_tail_ratio (j : ℕ) :
    (1/4:ℝ)^demandWordLength (j+1) / (1/9:ℝ)^demandWordLength j ≤ (27/32:ℝ)^demandWordLength j := by
  let k := demandWordLength j
  let l := demandWordLength (j+1)
  have h : (4:ℝ)^l * 4^j = 16^k * 4 := by
    rw [← pow_add]
    change (4:ℝ)^(demandWordLength (j+1)+j) = _
    rw [demandWordLength_succ_add, pow_add, pow_mul]
    norm_num [k]
  have hj : (4:ℝ)^j ≤ (3/2:ℝ)^k := calc
    _ ≤ ((3/2:ℝ)^4)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3/2:ℝ)^(4*j) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (demandWordLength_four_mul_le j)
  change (1/4:ℝ)^l / (1/9)^k ≤ _
  calc
    _ = (9:ℝ)^k * 4^j / (16^k * 4) := by
      rw [← h, div_pow, div_pow, one_pow, one_pow]
      field_simp
    _ ≤ (9/16:ℝ)^k * (3/2)^k := by
      rw [div_pow]
      calc
        _ = ((9:ℝ)^k / 16^k) * ((4:ℝ)^j/4) := by ring
        _ ≤ _ := by gcongr; linarith [show 0 ≤ (4:ℝ)^j by positivity]
    _ = _ := by rw [← mul_pow]; norm_num [k]

private lemma high_score_bound (j : ℕ) :
    score (parameter (1/9) j) / (1-parameter (1/9) j) ≤
      2 * (demandWordLength j : ℝ) * (8/9:ℝ)^demandWordLength j + (4/3) * (27/32:ℝ)^demandWordLength j := by
  let u := parameter (1/9) j
  let k := demandWordLength j
  let a := u/4
  let b := blueLetter u
  let x := blueOdds u
  let f := fun i => a^demandWordLength i * miss u (demandWordLength i)
  have hu : 0 < u ∧ u < 1 := parameter_mem (by norm_num) j
  have hup : 1/2 ≤ u := by
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/9:ℝ))
      (by norm_num : (1/9:ℝ) ≤ 1) (demandWordLength_two_le j)
    norm_num at h
    dsimp [u,parameter]
    linarith
  have hδ : 1-u = (1/9:ℝ)^k := by simp [u, parameter,k]
  have hx : 0 < x := blueOdds_pos hu
  have hb : 0 < b := blueLetter_pos hu.1
  have ha : 0 ≤ a := by dsimp [a]; linarith [hu.1]
  have hratio : a/b ≤ 8 := by
    rw [div_le_iff₀ hb]
    have h := liftParam_ge ⟨hu.1.le,hu.2.le⟩
    dsimp [a,b,blueLetter]
    linarith
  have hpre (i : ℕ) (hi : i < j+1) : f i ≤ x * (8:ℝ)^k := by
    calc
      f i ≤ a^(demandWordLength i) * (x/b^(demandWordLength i)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
        change x / (x+b^(demandWordLength i)) ≤ _
        exact div_le_div_of_nonneg_left hx.le (pow_pos hb _) (le_add_of_nonneg_left hx.le)
      _ = x * (a/b)^(demandWordLength i) := by rw [div_pow a b (demandWordLength i)]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hx.le
        exact (pow_le_pow_left₀ (div_nonneg ha hb.le) hratio _).trans
          (pow_le_pow_right₀ (by norm_num) (demandWordLength_strictMono.monotone (by omega)))
  have hsmall : (∑ i ∈ range (j+1), f i) ≤ (k : ℝ) * (x*(8:ℝ)^k) := by
    calc
      _ ≤ ∑ _ ∈ range (j+1), x*(8:ℝ)^k := sum_le_sum fun i hi => hpre i (mem_range.mp hi)
      _ = ((j+1 : ℕ) : ℝ) * (x*(8:ℝ)^k) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := demandWordLength_four_mul_le j
        have := demandWordLength_two_le j
        exact_mod_cast (show j+1 ≤ k by dsimp [k]; omega)
  have hlen (n : ℕ) : demandWordLength (j+1)+n ≤ demandWordLength (n+(j+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := demandWordLength_strictMono (show n+(j+1) < (n+1)+(j+1) by omega)
      omega
  have hf : Summable f := score_summable hu
  have hlarge : (∑' n, f (n+(j+1))) ≤ (4/3:ℝ)*(1/4:ℝ)^demandWordLength (j+1) := by
    have hgeom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) < 1)
    calc
      _ ≤ ∑' n : ℕ, (1/4:ℝ)^demandWordLength (j+1) * (1/4:ℝ)^n := by
        refine ((summable_nat_add_iff (j+1)).2 hf).tsum_le_tsum
          (fun n => ?_) (hgeom.mul_left _)
        calc
          _ ≤ a^demandWordLength (n+(j+1)) :=
            mul_le_of_le_one_right (pow_nonneg ha _) (miss_bounds hu _).2
          _ ≤ (1/4:ℝ)^demandWordLength (n+(j+1)) := pow_le_pow_left₀ ha (by dsimp [a]; linarith [hu.2]) _
          _ ≤ _ := by
            rw [← pow_add]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlen n)
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hsum : score u ≤ (k:ℝ) * (x*8^k) + (4/3:ℝ)*(1/4:ℝ)^demandWordLength (j+1) := by
    change (∑' i, f i) ≤ _
    rw [← hf.sum_add_tsum_nat_add (j+1)]
    exact add_le_add hsmall hlarge
  have hxx : x ≤ 2*(1-u)^2 := by
    dsimp [x]
    rw [blueOdds_eq hu, div_le_iff₀ hu.1]
    have hp := mul_le_mul_of_nonneg_right hup (sq_nonneg (1-u))
    nlinarith
  have huδ := sub_pos.mpr hu.2
  change score u / (1-u) ≤ _
  calc
    _ ≤ ((k:ℝ)*(x*8^k) + (4/3:ℝ)*(1/4:ℝ)^demandWordLength (j+1))/(1-u) :=
      div_le_div_of_nonneg_right hsum huδ.le
    _ ≤ ((k:ℝ)*((2*(1-u)^2)*8^k) + (4/3:ℝ)*(1/4:ℝ)^demandWordLength (j+1))/(1-u) := by
      gcongr
    _ = 2*(k:ℝ)*(8/9:ℝ)^k + (4/3:ℝ)*((1/4:ℝ)^demandWordLength (j+1)/(1/9:ℝ)^k) := by
      rw [add_div, hδ, show (8/9:ℝ)^k = 8^k * (1/9:ℝ)^k by
        rw [show (8/9:ℝ) = 8*(1/9) by norm_num, mul_pow]]
      have hp : (1/9:ℝ)^k ≠ 0 := by positivity
      generalize (1/9:ℝ)^k = d at hp ⊢
      field_simp [hp]
    _ ≤ _ := by gcongr; exact geometric_tail_ratio j

theorem tendsto_abelMean_inputLanguage_one :
    Tendsto (fun j => abelMean (proportion inputLanguage)
      (liftParam (liftParam (parameter (1/9) j)))) atTop (𝓝 1) := by
  have h (j : ℕ) : 0 < parameter (1/9) j ∧ parameter (1/9) j < 1 :=
    parameter_mem (by norm_num) j
  have hzero : Tendsto (fun j => score (parameter (1/9) j)/(1-parameter (1/9) j)) atTop (𝓝 0) := by
    have h1 := ((hasSum_coe_mul_geometric_of_norm_lt_one
      (r := (8/9:ℝ)) (by norm_num [Real.norm_eq_abs])).summable.tendsto_atTop_zero.comp
        demandWordLength_tendsto).const_mul (2:ℝ)
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 27/32) (by norm_num : (27/32:ℝ) < 1)).comp
        demandWordLength_tendsto).const_mul (4/3:ℝ)
    have ht : Tendsto (fun j => 2 * (demandWordLength j : ℝ) * (8/9:ℝ)^demandWordLength j +
        (4/3:ℝ)*(27/32:ℝ)^demandWordLength j) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_assoc] using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => div_nonneg (score_nonneg (h j)) (sub_pos.mpr (h j).2).le) high_score_bound
  have hp := parameter_tendsto (show (0:ℝ) < 1/9 ∧ (1/9:ℝ) < 1 by norm_num)
  have hx := (hp.div_const (2:ℝ)).mul ((hp.div_const (2:ℝ)).const_sub 1)
  have h0 := (hx.mul hzero).const_add 1
  have h1 := h0.inv₀ (by norm_num)
  simp_rw [abelMean_inputLanguage_eq (h _)]
  simpa using h1

end CesaroCFL
