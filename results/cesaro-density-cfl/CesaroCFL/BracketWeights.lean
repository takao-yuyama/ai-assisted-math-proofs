import CesaroCFL.Brackets

/-! The distribution of the unmatched parentheses under geometric length weighting. -/

namespace CesaroCFL.Brackets

open scoped ENNReal
open Classical

variable {L R : Type}

noncomputable def balancedMass (q : L ⊕ R → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' d : Dyck L R, weight q d.val

def unmatchedCloses (w : List (L ⊕ R)) : List L := (split w).1.map Prod.snd

def unmatchedOpens (w : List (L ⊕ R)) : List R := (split w).2.2.map Prod.fst

lemma weight_assemble (q : L ⊕ R → ℝ≥0∞) (cs : List (Dyck L R × L))
    (d : Dyck L R) (os : List (R × Dyck L R)) :
    weight q (assemble (cs, d, os)) =
      weight (fun p : Dyck L R × L => weight q p.1.val * q (.inl p.2)) cs *
      weight q d.val *
      weight (fun p : R × Dyck L R => q (.inr p.1) * weight q p.2.val) os := by
  have flat {A : Type} (f : A → List (L ⊕ R)) (s : List A) :
      weight q (s.flatMap f) = weight (fun a => weight q (f a)) s := by
    induction s with
    | nil => rfl
    | cons a s ih => simp [ih]
  simp [assemble, encodeClose, encodeOpen, flat, mul_assoc]

lemma tsum_split (q : L ⊕ R → ℝ≥0∞) (f : List L → List R → ℝ≥0∞) :
    (∑' w : List (L ⊕ R), weight q w * f (unmatchedCloses w) (unmatchedOpens w)) =
      balancedMass q * ∑' (cs : List L) (os : List R),
        weight (fun c => balancedMass q * q (.inl c)) cs *
        weight (fun o => balancedMass q * q (.inr o)) os * f cs os := by
  let qc (p : Dyck L R × L) := weight q p.1.val * q (.inl p.2)
  let qo (p : R × Dyck L R) := q (.inr p.1) * weight q p.2.val
  have h₁ : (∑' w : List (L ⊕ R), weight q w * f (unmatchedCloses w) (unmatchedOpens w)) =
      ∑' (cs : List (Dyck L R × L)) (d : Dyck L R) (os : List (R × Dyck L R)),
        weight qc cs * weight q d.val * weight qo os *
          f (cs.map Prod.snd) (os.map Prod.fst) := by
    rw [← partsEquiv.symm.tsum_eq (fun w => weight q w * f (unmatchedCloses w) (unmatchedOpens w))]
    simp only [ENNReal.tsum_prod']
    apply tsum_congr
    intro cs
    apply tsum_congr
    intro d
    apply tsum_congr
    intro os
    change weight q (assemble (cs,d,os)) * f (unmatchedCloses _) (unmatchedOpens _) = _
    simp [unmatchedCloses, unmatchedOpens, partsEquiv, qc, qo, weight_assemble]
  have ho (cs : List L) :
      (∑' os : List (R × Dyck L R), weight qo os * f cs (os.map Prod.fst)) =
      ∑' os : List R, weight (fun o => balancedMass q * q (.inr o)) os * f cs os := by
    rw [tsum_map_weight qo Prod.fst]
    have h (o : R) : (∑' p : {p : R × Dyck L R // p.1 = o}, qo p.val) =
        balancedMass q * q (.inr o) := by
      rw [tsum_fiber_fst qo]
      simp only [qo, ENNReal.tsum_mul_left, balancedMass]
      exact mul_comm _ _
    simp only [h]
  have hf (cs : List (Dyck L R × L)) (os : List (R × Dyck L R)) :
      (∑' d : Dyck L R, weight qc cs * weight q d.val * weight qo os *
          f (cs.map Prod.snd) (os.map Prod.fst)) =
      balancedMass q * (weight qc cs * weight qo os * f (cs.map Prod.snd) (os.map Prod.fst)) := by
    simp_rw [show ∀ (a b c d : ℝ≥0∞), a*b*c*d = b*(a*c*d) from by intros; ac_rfl,
      ENNReal.tsum_mul_right, balancedMass]
  rw [h₁]
  calc
    _ = ∑' (cs : List (Dyck L R × L)) (os : List (R × Dyck L R)) (d : Dyck L R),
        weight qc cs * weight q d.val * weight qo os *
          f (cs.map Prod.snd) (os.map Prod.fst) :=
      tsum_congr (fun _ => ENNReal.tsum_comm)
    _ = balancedMass q * ∑' (cs : List (Dyck L R × L)) (os : List (R × Dyck L R)),
        weight qc cs * weight qo os * f (cs.map Prod.snd) (os.map Prod.fst) := by
      simp_rw [hf, ENNReal.tsum_mul_left]
    _ = _ := by
      simp_rw [mul_assoc (weight qc _), ENNReal.tsum_mul_left, ho]
      rw [tsum_map_weight qc Prod.snd (fun cs => ∑' os : List R,
        weight (fun o => balancedMass q * q (.inr o)) os * f cs os)]
      have h (c : L) : (∑' p : {p : Dyck L R × L // p.2 = c}, qc p.val) =
          balancedMass q * q (.inl c) := by
        rw [tsum_fiber_snd qc]
        simp only [qc, ENNReal.tsum_mul_right, balancedMass]
      simp only [h, ENNReal.tsum_mul_left, mul_assoc]

lemma balancedMass_rec (q : L ⊕ R → ℝ≥0∞) :
    balancedMass q = 1 +
      ((∑' c, q (.inl c)) * (∑' o, q (.inr o))) * balancedMass q ^ 2 := by
  unfold balancedMass
  calc
    _ = (∑' d : Unit ⊕ (R × Dyck L R × L × Dyck L R), weight q (dyckEquiv d).val) :=
      (dyckEquiv.tsum_eq _).symm
    _ = 1 + ∑' p : R × Dyck L R × L × Dyck L R,
        q (.inr p.1) * (weight q p.2.1.val * (q (.inl p.2.2.1) * weight q p.2.2.2.val)) := by
      rw [tsum_sum_type]
      congr 1
      · simp [dyckEquiv, empty, tsum_fintype]
      · apply tsum_congr
        intro p
        simp [dyckEquiv, pair]
    _ = _ := by
      simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]
      ac_rfl

/-- Inverse of the change of geometric parameter caused by extracting unmatched brackets. -/
noncomputable def liftParam (t : ℝ) : ℝ := 2*t/(1+t^2)

lemma liftParam_mem {t : ℝ} (ht : 0 ≤ t ∧ t < 1) :
    0 ≤ liftParam t ∧ liftParam t < 1 := by
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) ht.1) (by positivity)
  · rw [liftParam, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne)]

lemma liftParam_pos {t : ℝ} (ht : 0 < t) : 0 < liftParam t := by
  unfold liftParam
  positivity

lemma balancedMass_liftParam (q : L ⊕ R → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t ∧ t < 1)
    (hc : (∑' c, q (.inl c)) = ENNReal.ofReal (liftParam t / 2))
    (ho : (∑' o, q (.inr o)) = ENNReal.ofReal (liftParam t / 2)) :
    balancedMass q = ENNReal.ofReal (1+t^2) := by
  let D := balancedMass q
  let s := liftParam t
  have hs := liftParam_mem ht
  have hq : (∑' a, q a) = ENNReal.ofReal s := by
    rw [tsum_sum_type, hc, ho, ← ENNReal.ofReal_add (div_nonneg hs.1 (by norm_num)) (div_nonneg hs.1 (by norm_num))]
    congr 1
    ring
  have hfin : (∑' w : List (L ⊕ R), weight q w) ≠ ∞ := by
    rw [tsum_list_weight, hq, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hs.2)).ne'
  have hD : D ≠ ∞ := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (weight q))
  have hD₁ : 1 ≤ D := (le_self_add (a := (1 : ℝ≥0∞))).trans_eq (balancedMass_rec q).symm
  let x := D * ENNReal.ofReal (s/2)
  have hx : x < 1 := by
    have he := tsum_split q (fun _ _ => 1)
    change (∑' w : List (L ⊕ R), weight q w * 1) =
      D * ∑' (cs : List L) (os : List R),
        weight (fun c => D * q (.inl c)) cs * weight (fun o => D * q (.inr o)) os * 1 at he
    simp only [mul_one, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_list_weight, hc, ho] at he
    change _ = D * ((1-x)⁻¹ * (1-x)⁻¹) at he
    by_contra h
    have hx' : 1 - x = 0 := tsub_eq_zero_of_le (le_of_not_gt h)
    rw [hx', ENNReal.inv_zero, ENNReal.top_mul_top, ENNReal.mul_top
      (ne_of_gt (zero_lt_one.trans_le hD₁))] at he
    exact hfin ((tsum_list_weight q).trans he)
  have h₁ : D.toReal = 1 + x.toReal^2 := by
    have h := balancedMass_rec q
    rw [hc,ho] at h
    change D = _ at h
    change D = 1 + (ENNReal.ofReal (s/2) * ENNReal.ofReal (s/2)) * D^2 at h
    have hv : D = 1 + x^2 := h.trans (by dsimp [x]; simp only [pow_two]; ac_rfl)
    have hn : x ≠ ∞ := ne_top_of_lt (hx.trans ENNReal.one_lt_top)
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.pow_ne_top hn),
      ENNReal.toReal_pow, ENNReal.toReal_one] using congrArg ENNReal.toReal hv
  have h₂ : x.toReal = D.toReal * (s/2) := by
    have hpos : 0 ≤ s/2 := div_nonneg hs.1 (by norm_num)
    rw [show x = D * ENNReal.ofReal (s/2) from rfl, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hpos]
  have h₃ : x.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt (hx.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).mpr hx
  have heq : x.toReal = t := by
    rw [h₁, show s/2 = t/(1+t^2) by dsimp [s, liftParam]; ring,
      ← mul_div_assoc, eq_div_iff (by positivity : 1+t^2 ≠ 0)] at h₂
    have hf : (x.toReal - t) * (1 - x.toReal*t) = 0 := by nlinarith only [h₂]
    have ht' : x.toReal*t < 1 := calc
      _ ≤ x.toReal := mul_le_of_le_one_right ENNReal.toReal_nonneg ht.2.le
      _ < 1 := h₃
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr ht'.ne'))
  apply (ENNReal.toReal_eq_toReal_iff' hD ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity), h₁, heq]

end CesaroCFL.Brackets
