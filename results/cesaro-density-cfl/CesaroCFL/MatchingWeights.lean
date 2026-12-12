import CesaroCFL.Blocks

/-! Weighted counting of greedy, ordered matching in the completed blue blocks. -/

namespace CesaroCFL

open Classical
open scoped ENNReal

noncomputable def indicator (p : Prop) : ℝ≥0∞ := if p then 1 else 0

namespace Blocks

lemma tsum_split (q : A ⊕ D → ℝ≥0∞) (f : List (List A × D) → ℝ≥0∞) :
    (∑' w : List (A ⊕ D), weight q w * f (split w).1) =
      (1 - ∑' a, q (.inl a))⁻¹ *
        ∑' ps : List (List A × D), weight (fun p => weight q (block p)) ps * f ps := by
  rw [← equiv.symm.tsum_eq (fun w => weight q w * f (split w).1), ENNReal.tsum_prod']
  simp only [equiv, Equiv.coe_fn_symm_mk, split_assemble, weight_assemble]
  simp_rw [show ∀ a b c : ℝ≥0∞, a*b*c = (a*c)*b from by intros; ac_rfl,
    ENNReal.tsum_mul_left, tsum_list_weight, ENNReal.tsum_mul_right]
  rw [mul_comm]
  rfl

end Blocks

section Matching

variable {β : Type*} (cap : β → ℕ) (q : β → ℝ≥0∞)

noncomputable def pass (h : ℕ) : ℝ≥0∞ :=
  ∑' b : {b // h ≤ cap b}, q b.val

noncomputable def fail (h : ℕ) : ℝ≥0∞ :=
  ∑' b : {b // ¬ h ≤ cap b}, q b.val

noncomputable def matchWeight (hs : List ℕ) : ℝ≥0∞ :=
  ∑' bs : List β, weight q bs * indicator (Matches cap hs bs)

lemma pass_add_fail (h : ℕ) :
    pass cap q h + fail cap q h = ∑' b, q b := (tsum_partition _ _).symm

lemma pass_le (h : ℕ) : pass cap q h ≤ ∑' b, q b :=
  le_self_add.trans_eq (pass_add_fail cap q h)

lemma fail_le (h : ℕ) : fail cap q h ≤ ∑' b, q b :=
  le_add_self.trans_eq (pass_add_fail cap q h)

lemma matchWeight_nil :
    matchWeight cap q [] = (1 - ∑' b, q b)⁻¹ := by
  simp [matchWeight, indicator, Matches.done, tsum_list_weight]

lemma matchWeight_cons (h : ℕ) (hs : List ℕ) :
    matchWeight cap q (h::hs) =
      pass cap q h * matchWeight cap q hs + fail cap q h * matchWeight cap q (h::hs) := by
  unfold matchWeight
  conv_lhs => rw [tsum_list_cons]
  simp only [Matches.nil_iff, List.cons_ne_nil, indicator, ite_false, mul_zero, zero_add,
    weight_cons]
  rw [tsum_partition (fun b => h ≤ cap b)]
  congr 1
  · simp only [Matches.cons_iff, fun b : {b // h ≤ cap b} => b.property, ↓reduceIte,
      mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pass]
  · simp only [Matches.cons_iff, fun b : {b // ¬ h ≤ cap b} => b.property, ↓reduceIte,
      mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, fail]

noncomputable def fitFactor (h : ℕ) : ℝ≥0∞ :=
  pass cap q h / (1 - fail cap q h)

lemma fitFactor_le_one (hq : (∑' b, q b) < 1) (h : ℕ) : fitFactor cap q h ≤ 1 := by
  have hf : fail cap q h < 1 := (fail_le cap q h).trans_lt hq
  rw [fitFactor, ENNReal.div_le_iff (tsub_pos_of_lt hf).ne' (by simp),
    one_mul]
  have hf' : fail cap q h ≠ ∞ := ne_top_of_lt (hf.trans ENNReal.one_lt_top)
  calc
    _ = pass cap q h + fail cap q h - fail cap q h := (ENNReal.add_sub_cancel_right hf').symm
    _ ≤ _ := tsub_le_tsub_right ((pass_add_fail cap q h).trans_le hq.le) _

lemma matchWeight_eq (hq : (∑' b, q b) < 1) (hs : List ℕ) :
    matchWeight cap q hs =
      (1 - ∑' b, q b)⁻¹ * weight (fitFactor cap q) hs := by
  induction hs with
  | nil => simp [matchWeight_nil]
  | cons h hs ih =>
    have hl : matchWeight cap q (h::hs) ≤ (1 - ∑' b, q b)⁻¹ := by
      rw [← tsum_list_weight]
      apply ENNReal.tsum_le_tsum
      intro bs
      exact mul_le_of_le_one_right' (by unfold indicator; split <;> simp)
    have hf : fail cap q h < 1 := (fail_le cap q h).trans_lt hq
    have hfin : matchWeight cap q (h::hs) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne') hl
    rw [solve_renewal hfin hf (matchWeight_cons cap q h hs), ih, weight_cons,
      fitFactor, div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl

end Matching

noncomputable def redWeight (a : ℝ≥0∞) (p : RedBlock) : ℝ≥0∞ :=
  a ^ p.1.length * a

noncomputable def blueWeight (b : ℝ≥0∞) (p : BlueBlock) : ℝ≥0∞ :=
  b ^ p.1.length * b

noncomputable def demandFactor (b : ℝ≥0∞) (p : RedBlock) : ℝ≥0∞ :=
  (demand p).elim 1 (fitFactor capacity (blueWeight b))

lemma weight_requests (b : ℝ≥0∞) (rs : List RedBlock) :
    weight (fitFactor capacity (blueWeight b)) (requests rs) = weight (demandFactor b) rs := by
  unfold requests
  rw [← weight_reverse (demandFactor b) rs]
  induction rs.reverse with
  | nil => rfl
  | cons r rs ih =>
    cases h : demand r <;> simp [h, demandFactor, ih]

lemma tsum_blueWeight (b : ℝ≥0∞) :
    (∑' p, blueWeight b p) = (31*b) / (1-b) := by
  have he (w : List Unit) : (∑' p : Fin 31, blueWeight b (w,p)) =
      weight (fun _ => b) w * (31*b) := by
    simp only [blueWeight, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, weight_const]
    ac_rfl
  rw [ENNReal.tsum_prod']
  simp_rw [he, ENNReal.tsum_mul_right, tsum_list_weight, tsum_fintype, Fintype.sum_unique]
  rw [div_eq_mul_inv, mul_comm]

lemma tsum_redWeight (a : ℝ≥0∞) :
    (∑' p, redWeight a p) = (2*a) / (1-2*a) := by
  have he (w : List Bool) : (∑' p : Bool, redWeight a (w,p)) =
      weight (fun _ => a) w * (2*a) := by
    simp only [redWeight, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, weight_const]
    ac_rfl
  rw [ENNReal.tsum_prod']
  simp_rw [he, ENNReal.tsum_mul_right, tsum_list_weight, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]
  norm_num

lemma pass_blueWeight (b : ℝ≥0∞) (h : ℕ) :
    pass capacity (blueWeight b) h = (∑' p, blueWeight b p) * b^h := by
  let e : BlueBlock ≃ {p : BlueBlock // h ≤ capacity p} :=
    ⟨fun p => ⟨(List.replicate h () ++ p.1, p.2),
      by simp [capacity]⟩,
      fun p => (p.val.1.drop h, p.val.2),
      fun p => by simp, fun p => by
        have hi : h ≤ p.val.1.length := p.property
        apply Subtype.ext
        change (List.replicate h () ++ p.val.1.drop h, p.val.2) = p.val
        have ht : List.replicate h () = p.val.1.take h :=
          List.length_injective (by simp [hi])
        rw [ht, List.take_append_drop]⟩
  rw [pass, ← e.tsum_eq (fun p => blueWeight b p.val), ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro p
  change b ^ (List.replicate h () ++ p.1).length * b = _
  simp only [List.length_append, List.length_replicate, blueWeight, pow_add]
  ac_rfl

lemma tsum_matchesWords (a b : ℝ≥0∞) (hb : (∑' p, blueWeight b p) < 1) :
    (∑' (x : List Red) (z : List Blue),
      weight (fun _ => a) x * weight (fun _ => b) z * indicator (MatchesWords x z)) =
      (1-2*a)⁻¹ * (1-b)⁻¹ * (1-∑' p, blueWeight b p)⁻¹ *
        (1-∑' p : RedBlock, redWeight a p * demandFactor b p)⁻¹ := by
  have hb' (p : BlueBlock) : weight (fun _ => b) (Blocks.block p) = blueWeight b p := by
    simp [Blocks.block, blueWeight, Function.comp_def]
  have ha' (p : RedBlock) : weight (fun _ => a) (Blocks.block p) = redWeight a p := by
    simp [Blocks.block, redWeight, Function.comp_def]
  have hz (x : List Red) :
      (∑' z : List Blue, weight (fun _ => b) z * indicator (MatchesWords x z)) =
      (1-b)⁻¹ * ((1-∑' p, blueWeight b p)⁻¹ *
        weight (demandFactor b) (Blocks.split x).1) := by
    have he := Blocks.tsum_split (fun _ : Blue => b)
      (fun ps => indicator (Matches capacity (requests (Blocks.split x).1) ps))
    unfold MatchesWords
    rw [he]
    simp only [hb', tsum_fintype, Fintype.sum_unique]
    rw [← matchWeight, matchWeight_eq _ _ hb, weight_requests]
  have hswap (x : List Red) :
      weight (fun _ => a) x * ((1-b)⁻¹ * ((1-∑' p, blueWeight b p)⁻¹ *
        weight (demandFactor b) (Blocks.split x).1)) =
      (1-b)⁻¹ * (1-∑' p, blueWeight b p)⁻¹ *
        (weight (fun _ => a) x * weight (demandFactor b) (Blocks.split x).1) := by ac_rfl
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, hz, hswap]
  rw [ENNReal.tsum_mul_left]
  have he := Blocks.tsum_split (fun _ : Red => a)
    (fun ps => weight (demandFactor b) ps)
  rw [he]
  simp only [ha', tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  have hm (xs : List RedBlock) :
      weight (redWeight a) xs * weight (demandFactor b) xs =
      weight (fun p => redWeight a p * demandFactor b p) xs := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [weight_cons, ← ih]
      ac_rfl
  simp_rw [hm, tsum_list_weight]
  norm_num
  ac_rfl

end CesaroCFL
