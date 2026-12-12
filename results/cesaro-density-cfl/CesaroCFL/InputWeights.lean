import CesaroCFL.Alphabet
import CesaroCFL.Density
import CesaroCFL.MatchingWeights

/-! Geometric length weighting of the input, followed by the two bracket extractions. -/

namespace CesaroCFL

open Brackets
open Classical
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

lemma wordCount_as_mass {A : Type} [Fintype A] [Nonempty A]
    (L : Language A) {s : ℝ} (hs : 0 ≤ s) :
    (mass (fun _ => ENNReal.ofReal (s / Fintype.card A)) L).toReal =
      ∑' n, proportion L n * s^n := by
  rw [mass_eq_tsum_ite, ← List.equivSigmaVector.symm.tsum_eq, ENNReal.tsum_sigma']
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ s / Fintype.card A := div_nonneg hs hn.le
  have hf (n : ℕ) :
      (∑' w : List.Vector A n, weight (fun _ => ENNReal.ofReal (s / Fintype.card A)) w.val *
        indicator (w.val ∈ L)) = ENNReal.ofReal (proportion L n * s^n) := by
    have hlen (w : List.Vector A n) : w.val.length = n := w.property
    simp only [weight_const, hlen, indicator, tsum_fintype, mul_ite,
      mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (countWords L n : ℝ≥0∞) * ENNReal.ofReal (s / Fintype.card A)^n = _
    rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [proportion, div_pow]
    ring

  change (∑' (n : ℕ) (w : List.Vector A n), weight
      (fun _ => ENNReal.ofReal (s / Fintype.card A)) w.val *
      indicator (w.val ∈ L)).toReal = _
  simp_rw [hf]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr (fun n => ENNReal.toReal_ofReal
    (mul_nonneg (proportion_nonneg L n) (pow_nonneg hs n)))

lemma abel_as_mass {A : Type} [Fintype A] [Nonempty A] (L : Language A) {s : ℝ}
    (hs : 0 ≤ s) :
    abelMean (proportion L) s =
      (1-s) * (mass (fun _ => ENNReal.ofReal (s / Fintype.card A)) L).toReal := by
  rw [wordCount_as_mass L hs]
  rfl

private lemma tsum_ofReal_const (A : Type) [Fintype A] (x : ℝ) :
    (∑' _ : A, ENNReal.ofReal x) = ENNReal.ofReal ((Fintype.card A : ℝ) * x) := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private lemma marginal_fst {A B : Type} [Fintype B] {x : ℝ} (_hx : 0 ≤ x)
    (f : List A → ℝ≥0∞) :
    (∑' w : List (A × B), weight (fun _ => ENNReal.ofReal x) w * f (w.map Prod.fst)) =
      ∑' v : List A, weight (fun _ => ENNReal.ofReal (Fintype.card B * x)) v * f v := by
  rw [tsum_map_weight (fun _ : A × B => ENNReal.ofReal x) Prod.fst f]
  have h (a : A) : (∑' p : {p : A × B // p.1 = a}, ENNReal.ofReal x) =
      ENNReal.ofReal (Fintype.card B * x) :=
    (tsum_fiber_fst (fun _ : A × B => ENNReal.ofReal x) a).trans (tsum_ofReal_const B x)
  simp_rw [h]

private lemma geometric_split {L R : Type} [Fintype L] [Fintype R] [Nonempty L] [Nonempty R]
    {v x : ℝ} (hv : 0 ≤ v ∧ v < 1) (_hx : 0 ≤ x)
    (hL : (Fintype.card L : ℝ) * x = liftParam v / 2)
    (hR : (Fintype.card R : ℝ) * x = liftParam v / 2)
    (f : List L → List R → ℝ≥0∞) :
    (∑' w : List (L ⊕ R), weight (fun _ => ENNReal.ofReal x) w * f (unmatchedCloses w) (unmatchedOpens w)) =
      ENNReal.ofReal (1+v^2) * ∑' (cs : List L) (os : List R),
        weight (fun _ => ENNReal.ofReal (v/Fintype.card L)) cs *
        weight (fun _ => ENNReal.ofReal (v/Fintype.card R)) os * f cs os := by
  have he := balancedMass_liftParam (fun _ : L ⊕ R => ENNReal.ofReal x) hv
    ((tsum_ofReal_const L x).trans (congrArg ENNReal.ofReal hL))
    ((tsum_ofReal_const R x).trans (congrArg ENNReal.ofReal hR))
  rw [tsum_split, he]
  have hmul : (1+v^2) * (liftParam v / 2) = v := by
    unfold liftParam
    field_simp
  have hCL : (1+v^2) * x = v/Fintype.card L := by
    have hpos : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (eq_div_iff hpos.ne').mpr
    rw [mul_assoc, mul_comm x, hL, hmul]
  have hCR : (1+v^2) * x = v/Fintype.card R := by
    have hpos : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (eq_div_iff hpos.ne').mpr
    rw [mul_assoc, mul_comm x, hR, hmul]
  rw [← hCL, ← hCR]
  simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1+v^2 by positivity)]

lemma card_red : Fintype.card Red = 4 := by norm_num [Red, Fintype.card_sum]
lemma card_blue : Fintype.card Blue = 32 := by norm_num [Blue, Fintype.card_sum]
lemma card_inner : Fintype.card Inner = 8 := by simp [Inner, Fintype.card_sum]
lemma card_input : Fintype.card Input = 512 := by
  simp [Input, Fintype.card_sum, Fintype.card_prod]

private lemma geometry_outer {v : ℝ} (hv : 0 ≤ v ∧ v < 1)
    (f : List Inner → List Blue → ℝ≥0∞) :
    (∑' w : List Input, weight (fun _ => ENNReal.ofReal (liftParam v/512)) w *
        f ((unmatchedCloses w).map Prod.fst) ((unmatchedOpens w).map Prod.fst)) =
      ENNReal.ofReal (1+v^2) * ∑' (y : List Inner) (z : List Blue),
        weight (fun _ => ENNReal.ofReal (v/8)) y *
        weight (fun _ => ENNReal.ofReal (v/32)) z * f y z := by
  have hinner : Fintype.card (Inner × Blue) = 256 := by
    simp [Fintype.card_prod]
  have hblue : Fintype.card (Blue × Inner) = 256 := by
    simp [Fintype.card_prod]
  have hn : 0 ≤ liftParam v/512 := div_nonneg (liftParam_mem hv).1 (by norm_num)
  rw [geometric_split hv hn (by rw [hinner]; push_cast; ring) (by rw [hblue]; push_cast; ring)
    (fun cs os => f (cs.map Prod.fst) (os.map Prod.fst))]
  simp only [hinner, hblue, Nat.cast_ofNat]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  have hz (y : List Inner) :
      (∑' os : List (Blue × Inner), weight (fun _ => ENNReal.ofReal (v/256)) os *
          f y (os.map Prod.fst)) =
        ∑' z : List Blue, weight (fun _ => ENNReal.ofReal (v/32)) z * f y z := by
    rw [marginal_fst (div_nonneg hv.1 (by norm_num)) (f y), card_inner]
    simp only [Nat.cast_ofNat]
    rw [show (8:ℝ) * (v/256) = v/32 by ring]
  simp_rw [hz]
  rw [marginal_fst (div_nonneg hv.1 (by norm_num))
    (fun y => ∑' z : List Blue, weight (fun _ => ENNReal.ofReal (v/32)) z * f y z), card_blue]
  simp only [Nat.cast_ofNat]
  rw [show (32:ℝ) * (v/256) = v/8 by ring]

private lemma geometry_inner {u : ℝ} (hu : 0 ≤ u ∧ u < 1) (f : List Red → ℝ≥0∞) :
    (∑' y : List Inner, weight (fun _ => ENNReal.ofReal (liftParam u/8)) y * f (unmatchedCloses y)) =
      (ENNReal.ofReal (1+u^2) * (1-ENNReal.ofReal u)⁻¹) *
        ∑' x : List Red, weight (fun _ => ENNReal.ofReal (u/4)) x * f x := by
  have hn := div_nonneg (liftParam_mem hu).1 (by norm_num : (0:ℝ) ≤ 8)
  rw [geometric_split hu hn (by rw [card_red]; push_cast; ring) (by rw [card_red]; push_cast; ring)
    (fun cs _ => f cs)]
  simp only [card_red, Nat.cast_ofNat]
  have hs : (∑' _ : Red, ENNReal.ofReal (u/4)) = ENNReal.ofReal u := by
    rw [tsum_ofReal_const Red (u/4), card_red]
    congr 1
    push_cast
    ring
  simp_rw [show ∀ a b c : ℝ≥0∞, a*b*c = b*(a*c) from by intros; ac_rfl,
    ENNReal.tsum_mul_right, tsum_list_weight, hs, ENNReal.tsum_mul_left]
  ac_rfl

lemma liftParam_balance (v : ℝ) : (1-liftParam v) * (1+v^2) = (1-v)^2 := by
  unfold liftParam
  field_simp
  ring

lemma abel_input_matches {u : ℝ} (hu : 0 ≤ u ∧ u < 1) :
    abelMean (proportion inputLanguage) (liftParam (liftParam u)) =
    (1-u) * (1-liftParam u) *
      (∑' (x : List Red) (z : List Blue),
        weight (fun _ => ENNReal.ofReal (u/4)) x *
        weight (fun _ => ENNReal.ofReal (liftParam u/32)) z *
        indicator (MatchesWords x z)).toReal := by
  let v := liftParam u
  have hv : 0 ≤ v ∧ v < 1 := liftParam_mem hu
  rw [abel_as_mass inputLanguage (liftParam_mem hv).1, card_input, Nat.cast_ofNat,
    mass_eq_tsum_ite]
  change (1-liftParam v) * (∑' w : List Input, weight
    (fun _ => ENNReal.ofReal (liftParam v/512)) w *
    indicator (MatchesWords (unmatchedCloses ((unmatchedCloses w).map Prod.fst)) ((unmatchedOpens w).map Prod.fst))).toReal = _
  rw [geometry_outer hv (fun y z => indicator (MatchesWords (unmatchedCloses y) z))]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [geometry_inner hu (fun x => ∑' z : List Blue,
    weight (fun _ => ENNReal.ofReal (v/32)) z * indicator (MatchesWords x z))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    (0 : ℝ) ≤ 1+v^2), ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1+u^2),
    ENNReal.toReal_inv]
  have he (x : ℝ) (hx : 0 ≤ x ∧ x < 1) :
      (1-ENNReal.ofReal x).toReal = 1-x := by
    rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hx.2.le)
      ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal hx.1]
  rw [he u hu]
  have halg : (1-liftParam v) * ((1+v^2) * ((1+u^2) * (1-u)⁻¹)) = (1-u)*(1-v) := by
    calc
      _ = ((1-liftParam v)*(1+v^2)) * ((1+u^2)*(1-u)⁻¹) := by ring
      _ = _ := by
        rw [liftParam_balance v]
        have h := liftParam_balance u
        change (1-v)*(1+u^2) = (1-u)^2 at h
        rw [pow_two (1-v)]
        calc
          _ = ((1-v)*((1-v)*(1+u^2)))*(1-u)⁻¹ := by ring
          _ = _ := by rw [h]; field_simp [hu.2.ne]
  have halg' : (1-liftParam v) * (1+v^2) * (1+u^2) * (1-u)⁻¹ = (1-u)*(1-v) := by
    simpa only [← mul_assoc] using halg
  simp only [← mul_assoc, halg']
  rfl

end CesaroCFL
