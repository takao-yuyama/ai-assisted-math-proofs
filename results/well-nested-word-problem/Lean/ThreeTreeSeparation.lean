import ThreeTreeSparse

/-! A finite version of the binary/ternary sparse-power limit obstruction. -/

namespace WellNestedWordProblem.ThreeTree

def cutoff (C L D : Nat) : Nat := (4*C+1) * (lattice D) * (L+1) + D + 1

def heightFor (C L : Nat) : Nat := advance (cutoff C L) (2*C+1) 0

theorem lattice_pos (D : Nat) : 0 < lattice D :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem unit_small {F n : Nat} (small : n < 2^F) : (n : Rat) * weight 2 F < 1 := by
  have scale : weight 2 F * denominator 2 F = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos (by decide) F))
  have lt : (n : Rat) < denominator 2 F := Rat.natCast_lt_natCast.mpr small
  apply Rat.lt_of_mul_lt_mul_right (c := denominator 2 F) _ (Rat.le_of_lt (denominator_pos (by decide) F))
  rw [Rat.mul_assoc, scale, Rat.mul_one, Rat.one_mul]
  exact lt

private theorem cutoff_bounds (C L D : Nat) :
    ((4*C : Nat) : Rat) * weight 2 (cutoff C L D) * (lattice D : Rat) < 1 ∧
    ((2*C : Nat) : Rat) * weight 2 (cutoff C L D) * (L : Rat) < 1 := by
  let g := lattice D
  let T := (4*C+1)*g
  have hg := lattice_pos D
  change 0 < g at hg
  have i : 4*C ≤ T := Nat.le_trans (by omega : 4*C ≤ 4*C+1) (Nat.le_mul_of_pos_right _ hg)
  have j : 4*C*g ≤ T := Nat.mul_le_mul_right g (by omega)
  have k : T ≤ T*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have a : (4*C)*g < cutoff C L D := by change _ < T*(L+1)+D+1; omega
  have z : 2*C ≤ T := by omega
  have v : (2*C)*L ≤ T*(L+1) := Nat.mul_le_mul z (by omega)
  have b : (2*C)*L < cutoff C L D := by change _ < T*(L+1)+D+1; omega
  have exponential : cutoff C L D < 2^(cutoff C L D) := Nat.lt_pow_self (by decide)
  have ua := unit_small (Nat.lt_trans a exponential)
  have ub := unit_small (Nat.lt_trans b exponential)
  simp only [Rat.natCast_mul] at ua ub ⊢
  constructor <;> grind

theorem base_bound {b : Nat} (hb : 2 ≤ b) (D : Nat) : weight b D ≤ weight 2 D := by
  have v : denominator 2 D ≤ denominator b D :=
    Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left hb D)
  have step := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (weight_pos (by decide : 0 < 2) D))
  have nb : 0 < b := by omega
  rw [show weight 2 D * denominator 2 D = 1 from
    Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos (by decide) D))] at step
  apply Rat.le_of_mul_le_mul_right _ (denominator_pos nb D)
  rw [show weight b D * denominator b D = 1 from
    Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos nb D))]
  exact step

/-- At height h an intermediate mass lies within C/2^h of the displayed digit sum. -/
structure Approx (b h C : Nat) (m : Rat) where
  digits : List Digit
  size : digits.length ≤ C
  low : -((C : Rat) * weight 2 h) ≤ m - digitSum b digits
  high : m - digitSum b digits ≤ (C : Rat) * weight 2 h

private theorem truncation {b h C D F : Nat} {m : Rat}
    (hb : 2 ≤ b) (A : Approx b h C m) (fh : F ≤ h)
    (gap' : ∀ d ∈ A.digits, d.depth ≤ D ∨ F ≤ d.depth) :
    let p := digitSum b (shallow D A.digits)
    let u := ((2*C : Nat) : Rat) * weight 2 F
    (∃ z : Int, p * denominator b D = z) ∧ -u ≤ m-p ∧ m-p ≤ u := by
  dsimp only
  constructor
  · apply scale_is_integer (by omega)
    intro d hd
    exact of_decide_eq_true (List.mem_filter.mp hd).2
  · let ds := tail D A.digits
    have narrow : ∀ d ∈ ds, F ≤ d.depth := by
      intro d hd
      obtain ⟨hm, ht⟩ := List.mem_filter.mp hd
      have H : D < d.depth := of_decide_eq_true ht
      have := gap' d hm
      omega
    obtain ⟨lo, hi⟩ := deep_error (by omega : 0 < b) ds narrow
    have len : ds.length ≤ C := Nat.le_trans (List.length_filter_le _ _) A.size
    have coeff : (ds.length : Rat) ≤ (C : Rat) := Rat.natCast_le_natCast.mpr len
    have lm := Rat.mul_le_mul_of_nonneg_right coeff (Rat.le_of_lt (weight_pos (by omega : 0 < b) F))
    have bc := Rat.mul_le_mul_of_nonneg_left (base_bound hb F) (show 0 ≤ (C : Rat) from Rat.natCast_nonneg)
    have hc := Rat.mul_le_mul_of_nonneg_left (weight_antitone (by decide : 0 < 2) fh) (show 0 ≤ (C : Rat) from Rat.natCast_nonneg)
    have split := split_sum b D A.digits
    change digitSum b A.digits = _ + digitSum b ds at split
    have l := A.low
    have u := A.high
    simp only [Rat.natCast_mul, Rat.natCast_ofNat]
    grind

/-- No mass uniformly separated from both endpoints can admit both approximations
at the height selected using only C and L. -/
theorem separation (C L : Nat) (m : Rat) (low : 1 ≤ m*(L : Rat))
    (high : m*(L : Rat) ≤ (L : Rat)-1)
    (A : Approx 2 (heightFor C L) C m) (B : Approx 3 (heightFor C L) C m) : False := by
  have hf : ∀ d, d ≤ cutoff C L d := by intro d; unfold cutoff; omega
  let ds := A.digits ++ B.digits
  have size : ds.length ≤ 2*C := by
    have a := A.size
    have b := B.size
    simp only [ds, List.length_append]
    omega
  obtain ⟨D, _, bounded, clear⟩ := gap hf (2*C) 0 ds size
  let F := cutoff C L D
  let p := digitSum 2 (shallow D A.digits)
  let q := digitSum 3 (shallow D B.digits)
  let e := ((2*C : Nat) : Rat) * weight 2 F
  obtain ⟨pi, pl, ph⟩ := truncation (by decide : 2 ≤ 2) A bounded
    (D := D) (fun d hd => clear d (List.mem_append_left _ hd))
  obtain ⟨qi, ql, qh⟩ := truncation (by decide : 2 ≤ 3) B bounded
    (D := D) (fun d hd => clear d (List.mem_append_right _ hd))
  change -e ≤ m-p at pl
  change m-p ≤ e at ph
  change -e ≤ m-q at ql
  change m-q ≤ e at qh
  obtain ⟨grid, margin⟩ := cutoff_bounds C L D
  have scale : ((4*C : Nat) : Rat) * weight 2 F = e+e := by
    simp only [e, Rat.natCast_mul, Rat.natCast_ofNat]; grind
  change ((4*C : Nat) : Rat) * weight 2 F * _ < 1 at grid
  rw [scale] at grid
  have equality : p=q := close_grids_equal pi qi (by grind) (by grind) grid
  change (∃ z : Int, p * denominator 2 D = z) at pi
  change (∃ z : Int, q * denominator 3 D = z) at qi
  rw [← equality] at qi
  obtain ⟨z, hz⟩ := common_integer pi qi
  have scaleLo := Rat.mul_le_mul_of_nonneg_right pl (show 0 ≤ (L : Rat) from Rat.natCast_nonneg)
  have scaleHi := Rat.mul_le_mul_of_nonneg_right ph (show 0 ≤ (L : Rat) from Rat.natCast_nonneg)
  change e*(L : Rat) < 1 at margin
  have apos : 0 < p*(L : Rat) := by grind
  have aneg : p*(L : Rat) < (1 : Rat)*(L : Rat) := by grind
  have pos : (0 : Rat) < p := Rat.lt_of_mul_lt_mul_right (by simpa [Rat.zero_mul] using apos) (show 0 ≤ (L : Rat) from Rat.natCast_nonneg)
  have neg : p < (1 : Rat) := Rat.lt_of_mul_lt_mul_right aneg (show 0 ≤ (L : Rat) from Rat.natCast_nonneg)
  rw [hz] at pos neg
  have ll : (0 : Int) < z := Rat.intCast_pos.mp pos
  have hh : z < (1 : Int) := Rat.intCast_lt_intCast.mp (by simpa using neg)
  omega

end WellNestedWordProblem.ThreeTree
