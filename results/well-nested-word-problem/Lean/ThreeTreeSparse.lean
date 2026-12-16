import Std

/-! Sparse signed powers in bases two and three, using only rational arithmetic. -/

namespace WellNestedWordProblem.ThreeTree

structure Digit where
  depth : Nat
  positive : Bool
  deriving DecidableEq, Repr

def denominator (b j : Nat) : Rat := (b ^ j : Nat)
def weight (b j : Nat) : Rat := 1 / denominator b j
def Digit.value (b : Nat) (v : Digit) : Rat :=
  if v.positive then weight b v.depth else -(weight b v.depth)
def digitSum (b : Nat) (ds : List Digit) : Rat := (ds.map (Digit.value b)).sum

theorem denominator_pos {b : Nat} (hb : 0 < b) (j : Nat) : 0 < denominator b j :=
  Rat.natCast_pos.mpr (Nat.pow_pos hb)

theorem weight_pos {b : Nat} (hb : 0 < b) (j : Nat) : 0 < weight b j := by
  apply (Rat.lt_div_iff (denominator_pos hb j)).2
  simp
  decide

theorem weight_antitone {b i j : Nat} (hb : 0 < b) (h : i ≤ j) :
    weight b j ≤ weight b i := by
  have ij : denominator b i ≤ denominator b j :=
    Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right hb h)
  have step := Rat.mul_le_mul_of_nonneg_left ij
    (show 0 ≤ weight b i from Rat.le_of_lt (weight_pos hb i))
  rw [show weight b i * denominator b i = 1 from
    Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos hb i))] at step
  exact Rat.le_of_mul_le_mul_right
    (by rw [show weight b j * denominator b j = 1 from
      Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos hb j))]; exact step)
    (denominator_pos hb j)

/-- Multiplying a sum of digits of depths at most D by b^D clears every denominator. -/
theorem scale_is_integer {b D : Nat} (hb : 0 < b) (ds : List Digit)
    (bounded : ∀ d ∈ ds, d.depth ≤ D) :
    ∃ z : Int, digitSum b ds * denominator b D = (z : Rat) := by
  induction ds with
  | nil => exact ⟨0, by simp [digitSum]⟩
  | cons d ds ih =>
    obtain ⟨z, hz⟩ := ih (fun x hx => bounded x (by simp [hx]))
    have le := bounded d (by simp)
    let m := b ^ (D - d.depth)
    have factor : denominator b D = denominator b d.depth * (m : Rat) := by
      unfold denominator
      rw [← Rat.natCast_mul]
      exact congrArg (fun x : Nat => (x : Rat))
        (by dsimp [m]; rw [← Nat.pow_add]; congr 1; omega)
    have scaled : weight b d.depth * denominator b D = (m : Rat) := by
      rw [factor, ← Rat.mul_assoc]
      rw [show weight b d.depth * denominator b d.depth = 1 from
        Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos hb d.depth))]
      simp
    cases e : d.positive
    · refine ⟨-(m : Int) + z, ?_⟩
      simp only [digitSum, List.map_cons, List.sum_cons]
      change (d.value b + digitSum b ds) * _ = _
      simp [Digit.value, e, Rat.add_mul, Rat.neg_mul, scaled, hz, Rat.intCast_natCast]
    · refine ⟨(m : Int) + z, ?_⟩
      simp only [digitSum, List.map_cons, List.sum_cons]
      change (d.value b + digitSum b ds) * _ = _
      simp [Digit.value, e, Rat.add_mul, scaled, hz, Rat.intCast_natCast]

/-- All the deep digits, of either sign, contribute at most one last-place unit each. -/
theorem deep_error {b D : Nat} (hb : 0 < b) (ds : List Digit)
    (deep : ∀ d ∈ ds, D ≤ d.depth) :
    -((ds.length : Rat) * weight b D) ≤ digitSum b ds ∧
    digitSum b ds ≤ (ds.length : Rat) * weight b D := by
  induction ds with
  | nil => simp [digitSum]
  | cons d ds ih =>
    obtain ⟨lo, hi⟩ := ih (fun x hx => deep x (by simp [hx]))
    have pos := weight_pos hb d.depth
    have small := weight_antitone hb (deep d (by simp))
    have dlo : -(weight b D) ≤ d.value b := by
      cases e : d.positive <;> simp [Digit.value, e] <;> grind
    have dhi : d.value b ≤ weight b D := by
      cases e : d.positive <;> simp [Digit.value, e] <;> grind
    change -((↑(ds.length + 1) : Rat) * weight b D) ≤ d.value b + digitSum b ds ∧
      d.value b + digitSum b ds ≤ (↑(ds.length + 1) : Rat) * weight b D
    simp only [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
    grind

/-- A shallow digit sum common to base two and base three is an integer. -/
theorem common_integer {p : Rat} {D : Nat} (h₂ : ∃ z : Int, p * denominator 2 D = z)
    (h₃ : ∃ z : Int, p * denominator 3 D = z) : ∃ z : Int, p = (z : Rat) := by
  have dvd_of_scaled {a : Nat} (pos : 0 < a) {z : Int} (hz : p * (a : Rat) = z) :
      p.den ∣ a := by
    have P : p = mkRat z a := by
      rw [Rat.mkRat_eq_div, ← hz]
      exact (Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))).symm
    obtain ⟨c, _, _, hc⟩ := Rat.normalize_num_den' z a (by omega)
    rw [Rat.normalize_eq_mkRat, ← P] at hc
    exact ⟨c, hc⟩
  obtain ⟨u, hu⟩ := h₂
  obtain ⟨v, hv⟩ := h₃
  have h2 := dvd_of_scaled (a := 2^D) (Nat.pow_pos (by decide)) hu
  have h3 := dvd_of_scaled (a := 3^D) (Nat.pow_pos (by decide)) hv
  have cop : Nat.Coprime (2^D) (3^D) :=
    ((show Nat.Coprime 2 3 by decide).pow_left D).pow_right D
  have hden := Nat.dvd_gcd h2 h3
  rw [show Nat.gcd (2^D) (3^D) = 1 from cop] at hden
  have one := Nat.eq_one_of_dvd_one hden
  refine ⟨p.num, ?_⟩
  have repr := Rat.mkRat_self p
  rw [Rat.mkRat_eq_div, one] at repr
  rw [show (↑(1 : Nat) : Rat) = 1 by rfl] at repr
  simpa using ((congrArg (· * (1 : Rat)) repr).trans (Rat.mul_one _)).symm.trans
    (Rat.div_mul_cancel (by decide : (1 : Rat) ≠ 0))

/-- Iterate a cutoff function, with the initial cutoff supplied as last argument. -/
def advance (f : Nat → Nat) : Nat → Nat → Nat
  | 0, d => d
  | n+1, d => advance f n (f d)

theorem le_advance {f : Nat → Nat} (hf : ∀ d, d ≤ f d) (n d : Nat) :
    d ≤ advance f n d := by
  induction n generalizing d with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (hf d) (ih (f d))

/-- At most n occupied depths leave one of n+1 successive open cutoff intervals empty. -/
theorem gap {f : Nat → Nat} (hf : ∀ d, d ≤ f d) (n d : Nat) (ds : List Digit)
    (size : ds.length ≤ n) :
    ∃ D, d ≤ D ∧ f D ≤ advance f (n+1) d ∧ ∀ x ∈ ds, x.depth ≤ D ∨ f D ≤ x.depth := by
  induction n generalizing d ds with
  | zero =>
    have e : ds = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨d, Nat.le_refl _, Nat.le_refl _, by simp [e]⟩
  | succ n ih =>
    by_cases clear : ∀ x ∈ ds, x.depth ≤ d ∨ f d ≤ x.depth
    · exact ⟨d, Nat.le_refl _, le_advance hf (n+1) (f d), clear⟩
    · have inside : ∃ x ∈ ds, d < x.depth ∧ x.depth < f d := by
        grind
      obtain ⟨x, hx, _, upper⟩ := inside
      let rest := ds.filter (fun t => decide (f d ≤ t.depth))
      have shorter : rest.length < ds.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨x, hx, by simp; omega⟩
      obtain ⟨D, hd, hi, whole⟩ := ih (f d) rest (by omega)
      refine ⟨D, Nat.le_trans (hf d) hd, hi, ?_⟩
      intro t ht
      by_cases hin : f d ≤ t.depth
      · exact whole t (by simp [rest, ht, hin])
      · left; omega

def shallow (D : Nat) (ds : List Digit) : List Digit := ds.filter (fun t => decide (t.depth ≤ D))
def tail (D : Nat) (ds : List Digit) : List Digit := ds.filter (fun t => decide (D < t.depth))

theorem split_sum (b D : Nat) (ds : List Digit) :
    digitSum b ds = digitSum b (shallow D ds) + digitSum b (tail D ds) := by
  induction ds with
  | nil => simp [digitSum, shallow, tail, Rat.zero_add]
  | cons d ds ih =>
    by_cases h : d.depth ≤ D
    · have hc : ¬ D < d.depth := by omega
      simp [digitSum, shallow, tail, h, hc] at *
      grind
    · have hc : D < d.depth := by omega
      simp [digitSum, shallow, tail, h, hc] at *
      grind

def lattice (D : Nat) : Nat := 2^D * 3^D

/-- Distinct points of the two grids have scaled distance at least 1. -/
theorem close_grids_equal {D : Nat} {p q e : Rat}
    (hp : ∃ z : Int, p * denominator 2 D = z)
    (hq : ∃ z : Int, q * denominator 3 D = z)
    (lo : -e ≤ p-q) (hi : p-q ≤ e) (small : e * (lattice D : Rat) < 1) : p = q := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  let grid := (lattice D : Rat)
  have gridpos : 0 < grid := Rat.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have grille : grid = denominator 2 D * denominator 3 D := by simp [grid, lattice, denominator, Rat.natCast_mul]
  let n : Int := u * (3^D : Nat) - v * (2^D : Nat)
  have id : (p-q)*grid = (n : Rat) := by
    simp [n, ← hu, ← hv, grille, denominator]
    grind
  have low := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt gridpos)
  have high := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt gridpos)
  rw [id, Rat.neg_mul] at low
  rw [id] at high
  have l : (-1 : Rat) < (n : Rat) := by change e * grid < 1 at small; grind
  have h : (n : Rat) < 1 := by change e * grid < 1 at small; grind
  have lint : (-1 : Int) < n := Rat.intCast_lt_intCast.mp (by simpa using l)
  have hint : n < (1 : Int) := Rat.intCast_lt_intCast.mp (by simpa using h)
  have zero : n = 0 := by omega
  rw [zero] at id
  have diff : p-q = 0 := by
    have := congrArg (· / grid) id
    rw [Rat.mul_div_cancel (Rat.ne_of_gt gridpos)] at this
    simpa [Rat.div_def, Rat.zero_mul] using this
  grind

end WellNestedWordProblem.ThreeTree
