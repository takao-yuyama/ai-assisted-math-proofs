import CesaroCFL.InputWeights

/-! Exact acceptance under geometric length weighting. -/

namespace CesaroCFL

open Brackets Classical
open scoped ENNReal

noncomputable def blueRate (v : ℝ) : ℝ := 31*(v/32)/(1-v/32)

noncomputable def blueLetter (u : ℝ) : ℝ := liftParam u / 32

noncomputable def blueOdds (u : ℝ) : ℝ := (1-blueRate (liftParam u))/blueRate (liftParam u)

noncomputable def miss (u : ℝ) (h : ℕ) : ℝ :=
  blueOdds u / (blueOdds u + blueLetter u ^ h)

noncomputable def score (u : ℝ) : ℝ :=
  ∑' j : ℕ, (u/4) ^ demandWordLength j * miss u (demandWordLength j)

lemma blueRate_mem {v : ℝ} (hv : 0 < v ∧ v < 1) :
    0 < blueRate v ∧ blueRate v < 1 := by
  have h : 0 < 1-v/32 := by linarith [hv.2]
  constructor
  · exact div_pos (by linarith [hv.1]) h
  · rw [blueRate, div_lt_one h]
    linarith [hv.2]

private lemma blueRate_balance {v : ℝ} (hv : v < 1) :
    (1-v/32)*(1-blueRate v) = 1-v := by
  have hd : 1-v/32 ≠ 0 := by linarith
  rw [blueRate, mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hd]
  ring

lemma blueRate_mass {v : ℝ} (hv : 0 ≤ v ∧ v < 1) :
    (∑' p, blueWeight (ENNReal.ofReal (v/32)) p) = ENNReal.ofReal (blueRate v) := by
  have h : 0 < 1-v/32 := by linarith [hv.2]
  have hd : ENNReal.ofReal (1-v/32) = 1-ENNReal.ofReal (v/32) := by
    simpa using ENNReal.ofReal_sub 1 (show 0 ≤ v/32 by linarith [hv.1])
  rw [tsum_blueWeight, blueRate, ENNReal.ofReal_div_of_pos h, hd,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 31)]
  norm_num

private lemma redRate_mass {u : ℝ} (hu : 0 ≤ u ∧ u < 1) :
    (∑' p, redWeight (ENNReal.ofReal (u/4)) p) =
    ENNReal.ofReal ((u/2)/(1-u/2)) := by
  have h : 0 < 1-u/2 := by linarith [hu.2]
  have hd : ENNReal.ofReal (1-u/2) = 1-ENNReal.ofReal (u/2) := by
    simpa using ENNReal.ofReal_sub 1 (show 0 ≤ u/2 by linarith [hu.1])
  have ha : 2*ENNReal.ofReal (u/4) = ENNReal.ofReal (u/2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [tsum_redWeight, ha, ENNReal.ofReal_div_of_pos h, hd]

lemma blueOdds_eq {u : ℝ} (hu : 0 < u ∧ u < 1) :
    blueOdds u = (16/31) * (1-u)^2 / u := by
  let v := liftParam u
  have hvlt : v < 1 := (liftParam_mem ⟨hu.1.le,hu.2⟩).2
  have hbalance : 1-v = (1-u)^2/(1+u^2) :=
    (eq_div_iff (by positivity)).mpr (liftParam_balance u)
  calc
    blueOdds u = (1-v)/(31*(v/32)) := by
      change (1-blueRate v)/blueRate v = _
      have h : (1-blueRate v) * (1-v/32) = 1-v :=
        (mul_comm _ _).trans (blueRate_balance hvlt)
      conv_lhs => arg 2; unfold blueRate
      rw [div_div_eq_mul_div,h]
    _ = _ := by
      rw [hbalance]
      dsimp [v,liftParam]
      field_simp [hu.1.ne']
      ring

lemma blueLetter_pos {u : ℝ} (hu : 0 < u) : 0 < blueLetter u :=
  div_pos (liftParam_pos hu) (by norm_num)

lemma blueOdds_pos {u : ℝ} (hu : 0 < u ∧ u < 1) : 0 < blueOdds u := by
  rw [blueOdds_eq hu]
  exact div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hu.2) _)) hu.1

lemma miss_bounds {u : ℝ} (hu : 0 < u ∧ u < 1) (h : ℕ) :
    0 ≤ miss u h ∧ miss u h ≤ 1 := by
  have hx := blueOdds_pos hu
  have hb := blueLetter_pos hu.1
  constructor
  · unfold miss; positivity
  · unfold miss
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (pow_nonneg hb.le h))

lemma demandWordLength_ge (j : ℕ) : j ≤ demandWordLength j := by rw [demandWordLength_eq]; exact Nat.le_add_left _ _

lemma score_summable {u : ℝ} (hu : 0 < u ∧ u < 1) :
    Summable (fun j : ℕ => (u/4) ^ demandWordLength j * miss u (demandWordLength j)) := by
  have ha : 0 ≤ u/4 ∧ u/4 < 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg ha.1 _) (miss_bounds hu _).1)
    (fun j => ?_) (summable_geometric_of_lt_one ha.1 ha.2)
  calc
    _ ≤ (u/4) ^ demandWordLength j := mul_le_of_le_one_right (pow_nonneg ha.1 _) (miss_bounds hu _).2
    _ ≤ _ := pow_le_pow_of_le_one ha.1 ha.2.le (demandWordLength_ge j)

lemma score_nonneg {u : ℝ} (hu : 0 < u ∧ u < 1) : 0 ≤ score u :=
  tsum_nonneg fun j => mul_nonneg (pow_nonneg (by linarith [hu.1]) _) (miss_bounds hu _).1

private lemma miss_eq {u : ℝ} (hu : 0 < u ∧ u < 1) (h : ℕ) :
    (1-fitFactor capacity (blueWeight (ENNReal.ofReal (blueLetter u))) h).toReal = miss u h := by
  let v := liftParam u
  let b := ENNReal.ofReal (blueLetter u)
  let q := blueWeight b
  let r := blueRate v
  have hv : 0 < v ∧ v < 1 := ⟨liftParam_pos hu.1, (liftParam_mem ⟨hu.1.le,hu.2⟩).2⟩
  have hr : 0 < r ∧ r < 1 := blueRate_mem hv
  have htot : (∑' p, q p) = ENNReal.ofReal r := blueRate_mass ⟨hv.1.le,hv.2⟩
  have htotlt : (∑' p, q p) < 1 := by
    rw [htot]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr.2
  let p := pass capacity q h
  let f := fail capacity q h
  have hp : p.toReal = r * blueLetter u ^ h := by
    change (pass capacity (blueWeight b) h).toReal = _
    rw [pass_blueWeight, ENNReal.toReal_mul, ENNReal.toReal_pow]
    change (∑' p, q p).toReal * b.toReal ^ h = _
    rw [htot, ENNReal.toReal_ofReal hr.1.le, show b.toReal = blueLetter u from
      ENNReal.toReal_ofReal (blueLetter_pos hu.1).le]
  have hpl : p < 1 := (pass_le capacity q h).trans_lt htotlt
  have hfl : f < 1 := (fail_le capacity q h).trans_lt htotlt
  have he := pass_add_fail capacity q h
  change p + f = _ at he
  rw [htot] at he
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (ne_top_of_lt (hpl.trans ENNReal.one_lt_top))
    (ne_top_of_lt (hfl.trans ENNReal.one_lt_top)), ENNReal.toReal_ofReal hr.1.le, hp] at he'
  have hfr : f.toReal = r - r*(blueLetter u)^h := by linarith
  change (1 - fitFactor capacity q h).toReal = _
  rw [ENNReal.toReal_sub_of_le (fitFactor_le_one _ _ htotlt _) ENNReal.one_ne_top,
    ENNReal.toReal_one, fitFactor, ENNReal.toReal_div,
    ENNReal.toReal_sub_of_le hfl.le ENNReal.one_ne_top, ENNReal.toReal_one]
  change 1 - p.toReal / (1-f.toReal) = _
  rw [hp,hfr]
  have hb := pow_nonneg (blueLetter_pos hu.1).le h
  have hd : 0 < 1 - r + r*(blueLetter u)^h :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hr.2) (mul_nonneg hr.1.le hb)
  have hd' : 0 < (1-r)/r + (blueLetter u)^h :=
    add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr hr.2) hr.1) hb
  unfold miss blueOdds
  change 1 - (r * blueLetter u ^ h) / (1 - (r - r * blueLetter u ^ h)) =
    ((1-r)/r) / ((1-r)/r + (blueLetter u)^h)
  rw [show 1-(r-r*blueLetter u^h) = 1-r+r*blueLetter u^h by ring]
  field_simp [hr.1.ne', hd.ne', hd'.ne']
  ring

private lemma total_loss {u : ℝ} (hu : 0 < u ∧ u < 1) :
    (∑' p : RedBlock, redWeight (ENNReal.ofReal (u/4)) p *
        (1 - demandFactor (ENNReal.ofReal (blueLetter u)) p)).toReal =
      (u/2) * score u := by
  let a := ENNReal.ofReal (u/4)
  let b := ENNReal.ofReal (blueLetter u)
  let F (p : RedBlock) := redWeight a p * (1-demandFactor b p)
  change (∑' p, F p).toReal = _
  rw [tsum_partition (fun p : RedBlock => IsDemandWord p.1) F]
  have hzero (p : {p : RedBlock // ¬ IsDemandWord p.1}) : F p.val = 0 := by
    simp [F, demandFactor, demand, p.property]
  simp_rw [hzero]
  rw [tsum_zero, add_zero]
  let e : ℕ × Bool ≃ {p : RedBlock // IsDemandWord p.1} := by
    apply Equiv.ofBijective (fun p => ⟨(demandWord p.1,p.2), ⟨p.1,rfl⟩⟩)
    constructor
    · rintro ⟨i,d⟩ ⟨j,e⟩ h
      have hp := Prod.mk.inj (congrArg Subtype.val h :
        (demandWord i,d) = (demandWord j,e))
      exact Prod.ext (demandWord_injective hp.1) hp.2
    · intro p
      obtain ⟨j,hj⟩ := p.property
      refine ⟨(j,p.val.2),Subtype.ext ?_⟩
      change (demandWord j,p.val.2) = p.val
      exact Prod.ext hj.symm rfl
  rw [← e.tsum_eq (fun p => F p.val)]
  have hfin (p : ℕ × Bool) : F (e p).val ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hf (p : ℕ × Bool) : (F (e p).val).toReal =
      (u/4) * ((u/4)^demandWordLength p.1 * miss u (demandWordLength p.1)) := by
    change (F (demandWord p.1,p.2)).toReal = _
    have hm : IsDemandWord (demandWord p.1) := ⟨p.1,rfl⟩
    have hd : demand (demandWord p.1,p.2) = some (demandWordLength p.1) := by
      unfold demand
      exact ite_eq_left hm
    unfold F
    rw [demandFactor,hd]
    change (redWeight a (demandWord p.1,p.2) *
      (1-fitFactor capacity (blueWeight b) (demandWordLength p.1))).toReal = _
    rw [ENNReal.toReal_mul, miss_eq hu]
    simp only [redWeight, ENNReal.toReal_mul, ENNReal.toReal_pow,
      show a.toReal = u/4 from ENNReal.toReal_ofReal (by linarith [hu.1]), demandWordLength]
    ring
  rw [ENNReal.tsum_prod']
  have hj (j : ℕ) : (∑' d : Bool, F (e (j,d)).val) ≠ ∞ := by
    rw [tsum_fintype, Fintype.sum_bool]
    exact ENNReal.add_ne_top.mpr ⟨hfin (j,true), hfin (j,false)⟩
  rw [ENNReal.tsum_toReal_eq hj]
  have hterm (j : ℕ) :
      (∑' d : Bool, F (e (j,d)).val).toReal = (u/2)*((u/4)^demandWordLength j * miss u (demandWordLength j)) := by
    rw [tsum_fintype,Fintype.sum_bool,ENNReal.toReal_add (hfin (j,true)) (hfin (j,false)),
      hf,hf]
    ring
  simp_rw [hterm,tsum_mul_left,score]

/-- Normalized Abel mean of the main manuscript's 512-letter language. -/
theorem abelMean_inputLanguage_eq {u : ℝ} (hu : 0 < u ∧ u < 1) :
    abelMean (proportion inputLanguage) (liftParam (liftParam u)) =
      (1 + (u/2)*(1-u/2) * (score u / (1-u)))⁻¹ := by
  let v := liftParam u
  let a := ENNReal.ofReal (u/4)
  let b := ENNReal.ofReal (blueLetter u)
  let C := ∑' p, redWeight a p
  let B := ∑' p, blueWeight b p
  let F := ∑' p, redWeight a p * demandFactor b p
  let E := ∑' p, redWeight a p * (1-demandFactor b p)
  have hv : 0 < v ∧ v < 1 := ⟨liftParam_pos hu.1, (liftParam_mem ⟨hu.1.le,hu.2⟩).2⟩
  have hB : B = ENNReal.ofReal (blueRate v) := blueRate_mass ⟨hv.1.le,hv.2⟩
  have hC : C = ENNReal.ofReal ((u/2)/(1-u/2)) := redRate_mass ⟨hu.1.le,hu.2⟩
  have hr := blueRate_mem hv
  have hBlt : B < 1 := by rw [hB]; simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr.2
  have hc : 0 ≤ (u/2)/(1-u/2) ∧ (u/2)/(1-u/2) < 1 := by
    have h : 0 < 1-u/2 := by linarith [hu.2]
    constructor
    · exact div_nonneg (by linarith [hu.1]) h.le
    · rw [div_lt_one h]; linarith [hu.2]
  have hClt : C < 1 := by rw [hC]; simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hc.2
  have hdem (p : RedBlock) : demandFactor b p ≤ 1 := by
    unfold demandFactor
    cases demand p
    · exact le_rfl
    · exact fitFactor_le_one _ _ hBlt _
  have hFE : F + E = C := by
    unfold F E C
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro p
    rw [← mul_add, add_tsub_cancel_of_le (hdem p), mul_one]
  have hF : F < 1 := (le_self_add.trans_eq hFE).trans_lt hClt
  have hE : E < 1 := (le_add_self.trans_eq hFE).trans_lt hClt
  have hEF := congrArg ENNReal.toReal hFE
  rw [ENNReal.toReal_add (ne_top_of_lt (hF.trans ENNReal.one_lt_top))
    (ne_top_of_lt (hE.trans ENNReal.one_lt_top)), hC, ENNReal.toReal_ofReal hc.1] at hEF
  have hLoss : E.toReal = (u/2)*score u := total_loss hu
  have h₂a : 2*a = ENNReal.ofReal (u/2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, show a = ENNReal.ofReal (u/4) from rfl,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hsub (x : ℝ≥0∞) (hx : x ≤ 1) : (1-x).toReal = 1-x.toReal := by
    rw [ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [abel_input_matches ⟨hu.1.le,hu.2⟩]
  change (1-u) * (1-v) *
    (∑' (x : List Red) (z : List Blue), weight (fun _ => a) x *
      weight (fun _ => b) z * indicator (MatchesWords x z)).toReal = _
  rw [tsum_matchesWords a b hBlt]
  change (1-u) * (1-v) * ((1-2*a)⁻¹ * (1-b)⁻¹ * (1-B)⁻¹ * (1-F)⁻¹).toReal = _
  rw [h₂a]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hav : ENNReal.ofReal (u/2) ≤ 1 := by
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [hu.2])
  have hbv : b ≤ 1 := by
    change ENNReal.ofReal (v/32) ≤ 1
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [hv.2])
  rw [hsub _ hav, hsub b hbv, hsub B hBlt.le, hsub F hF.le]

  rw [ENNReal.toReal_ofReal (show 0 ≤ u/2 by linarith [hu.1]),
    show b.toReal = v/32 from ENNReal.toReal_ofReal (blueLetter_pos hu.1).le,
    hB, ENNReal.toReal_ofReal hr.1.le]
  have hF' : 1-F.toReal = (1-u)/(1-u/2)+(u/2)*score u := by
    rw [hLoss] at hEF
    have he : 1 - u / 2 / (1 - u / 2) = (1-u)/(1-u/2) := by
      have h : 1-u/2 ≠ 0 := by linarith [hu.2]
      apply (eq_div_iff h).mpr
      rw [sub_mul,one_mul,div_mul_cancel₀ _ h]
      ring
    linarith only [hEF, he]
  rw [hF']
  have hden : 0 < (1-u)/(1-u/2)+(u/2)*score u :=
    add_pos_of_pos_of_nonneg (div_pos (by linarith [hu.2]) (by linarith [hu.2]))
      (mul_nonneg (by linarith [hu.1]) (score_nonneg hu))
  have hd : 0 < 1 + u/2 * (1-u/2) * (score u / (1-u)) := by
    have h : 0 < 1-u := by linarith [hu.2]
    have h' : 0 ≤ 1-u/2 := by linarith [hu.2]
    have := score_nonneg hu
    have := hu.1
    positivity
  have hb' : (1-v/32)⁻¹ * (1-blueRate v)⁻¹ = (1-v)⁻¹ := by
    rw [← mul_inv, blueRate_balance hv.2]
  have hprod : (1-u/2)⁻¹ * (1-v/32)⁻¹ * (1-blueRate v)⁻¹ =
      (1-u/2)⁻¹ * (1-v)⁻¹ := by rw [mul_assoc,hb']
  rw [hprod]
  have hu' : 0 < 1-u/2 := by linarith [hu.2]
  have hu'' : 2-u ≠ 0 := by linarith [hu.2]
  field_simp [hden.ne', hd.ne', hu'.ne', hu'', sub_ne_zero.mpr hv.2.ne',
    sub_ne_zero.mpr hu.2.ne']

end CesaroCFL
