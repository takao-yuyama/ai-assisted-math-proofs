import CesaroCFL.Input
import CesaroCFL.InputWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Fixed-width binary encoding, including the freely chosen final incomplete block. -/

namespace CesaroCFL

open Classical
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

private lemma card_vector (A : Type) [Fintype A] (n : ℕ) :
    Fintype.card (List.Vector A n) = Fintype.card A ^ n := by
  rw [Fintype.card_congr (Equiv.vectorEquivFin A n), Fintype.card_fun, Fintype.card_fin]

/-- A bijection from the 512 input symbols to the nine-bit words. -/
noncomputable def symbolCode : Input ≃ List.Vector Bool 9 :=
  Fintype.equivOfCardEq (by rw [card_input, card_vector]; decide)

noncomputable def code (a : Input) : List Bool := (symbolCode a).val

private lemma length_code (a : Input) : (code a).length = 9 := (symbolCode a).property

private lemma code_injective : Function.Injective code := fun _ _ h =>
  symbolCode.injective (Subtype.ext h)

noncomputable def encode (w : List Input) : List Bool := w.flatMap code

private def short : Language Bool := {w | w.length < 9}

private def coded : Language Bool := encode '' inputLanguage

def binaryLanguage : Language Bool := coded * short

private lemma isContextFree_short : short.IsContextFree := by
  let f : (Σ n : Fin 9, List.Vector Bool n.val) → List Bool := fun p => p.2.val
  have hf : Set.range f = short := by
    ext w
    constructor
    · rintro ⟨⟨n,v⟩,rfl⟩
      change v.val.length < 9
      exact v.property.symm ▸ n.isLt
    · intro hw
      exact ⟨⟨⟨w.length,hw⟩,⟨w,rfl⟩⟩,rfl⟩
  let ws := Finset.univ.image f
  have hw : (↑ws : Set (List Bool)) = short := by
    rw [← hf]
    ext w
    simp [ws]
  exact (congrArg (fun L : Set (List Bool) => Language.IsContextFree L) hw).mp (isContextFree_coe_finset ws)

theorem isContextFree_binaryLanguage : binaryLanguage.IsContextFree := by
  change (coded * short).IsContextFree
  exact (isContextFree_inputLanguage.flatMap code).mul isContextFree_short

private lemma length_encode (w : List Input) : (encode w).length = 9*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (code a ++ encode w).length = _
    simp [length_code, ih]
    omega

private lemma unique_code {v w : List Input} {p q : List Bool}
    (hp : p.length < 9) (hq : q.length < 9)
    (h : encode v ++ p = encode w ++ q) : v = w ∧ p = q := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨rfl,h⟩
    | cons b w =>
      have hl := congrArg List.length h
      simp [length_encode] at hl
      omega
  | cons a v ih =>
    cases w with
    | nil =>
      have hl := congrArg List.length h
      simp [length_encode] at hl
      omega
    | cons b w =>
      change (code a ++ encode v) ++ p = (code b ++ encode w) ++ q at h
      rw [List.append_assoc, List.append_assoc] at h
      have h1 := congrArg (List.take 9) h
      have hab : a = b := code_injective (by
        simpa only [List.take_left' (length_code a), List.take_left' (length_code b)] using h1)
      subst b
      obtain ⟨rfl,rfl⟩ := ih (List.append_cancel_left h)
      exact ⟨rfl,rfl⟩

private noncomputable def binaryEquiv :
    {w : List Input // w ∈ inputLanguage} × {w : List Bool // w ∈ short} ≃
      {w : List Bool // w ∈ binaryLanguage} := by
  apply Equiv.ofBijective (fun p => ⟨encode p.1.val ++ p.2.val,
    Language.append_mem_mul (show encode p.1.val ∈ coded
      from ⟨p.1.val,p.1.property,rfl⟩) (show p.2.val ∈ short from p.2.property)⟩)
  constructor
  · rintro ⟨v,p⟩ ⟨w,q⟩ h
    obtain ⟨ha,hb⟩ := unique_code p.property q.property (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  · rintro ⟨l,hl⟩
    obtain ⟨_,⟨v,hv,rfl⟩,p,hp,rfl⟩ := Language.mem_mul.mp hl
    exact ⟨(⟨v,hv⟩,⟨p,hp⟩),rfl⟩

private lemma mass_binary (q : ℝ≥0∞) :
    mass (fun _ => q) binaryLanguage = mass (fun _ => q^9) inputLanguage *
      mass (fun _ => q) short := by
  unfold mass
  rw [← binaryEquiv.tsum_eq (fun w => weight (fun _ => q) w.val)]
  calc
    _ = ∑' p : {w : List Input // w ∈ inputLanguage} × {w : List Bool // w ∈ short},
        weight (fun _ => q^9) p.1.val * weight (fun _ => q) p.2.val := by
      apply tsum_congr
      intro p
      change weight (fun _ => q) (encode p.1.val ++ p.2.val) = _
      simp [length_encode, pow_mul]
    _ = _ := tsum_prod_mul
      (fun w : {w : List Input // w ∈ inputLanguage} => weight (fun _ => q^9) w.val)
      (fun w : {w : List Bool // w ∈ short} => weight (fun _ => q) w.val)

private lemma mass_short (q : ℝ≥0∞) :
    mass (fun _ => q) short = ∑ n ∈ Finset.range 9, (2*q)^n := by
  rw [mass_eq_tsum_ite]
  have h (w : List Bool) : (if w ∈ short then (1 : ℝ≥0∞) else 0) =
      (if w.length < 9 then 1 else 0) := by
    by_cases hw : w.length < 9
    · simp only [ite_eq_left (show w ∈ short from hw), ite_eq_left hw]
    · simp only [ite_eq_right (show w ∉ short from hw), ite_eq_right hw]
  simp_rw [h]
  rw [tsum_list_weight_length (fun _ : Bool => q) (fun n => if n < 9 then 1 else 0)]
  simp only [tsum_fintype, Fintype.sum_bool, ← two_mul, mul_ite, mul_one, mul_zero]
  exact tsum_eq_sum (s := Finset.range 9) (fun n hn => ite_eq_right (by simpa using hn))

theorem abelMean_binaryLanguage {s : ℝ} (hs : 0 ≤ s ∧ s < 1) :
    abelMean (proportion binaryLanguage) s = abelMean (proportion inputLanguage) (s^9) := by
  rw [abel_as_mass binaryLanguage hs.1, abel_as_mass inputLanguage (pow_nonneg hs.1 _),
    mass_binary, card_input, Fintype.card_bool, Nat.cast_ofNat, Nat.cast_ofNat]
  have hq : (ENNReal.ofReal (s/2))^9 = ENNReal.ofReal (s^9/512) := by
    rw [← ENNReal.ofReal_pow (div_nonneg hs.1 (by norm_num)), div_pow]
    norm_num
  have hp : (2:ℝ≥0∞) * ENNReal.ofReal (s/2) = ENNReal.ofReal s := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [hq, mass_short, hp, ENNReal.toReal_mul, ENNReal.toReal_sum
    (fun n _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.1]
  have hgeom : (1-s) * (∑ n ∈ Finset.range 9, s^n) = 1-s^9 := by
    have h := geom_sum_mul s 9
    linarith only [h, (show (1-s)*(∑ n ∈ Finset.range 9,s^n) =
      -(∑ n ∈ Finset.range 9,s^n)*(s-1) by ring)]
  rw [← hgeom]
  ring

end CesaroCFL
