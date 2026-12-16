import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! The linear recurrence for the cost of isolated components in
relative geodesic polygons. A square-root potential pays for both the
number of pieces and the excess perimeter in each logarithmic cut. -/
namespace WellNestedWordProblem.CubicalGeometry.Polygon

private theorem fourth_power (k : Nat) (hk : 16 ≤ k) : k^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | @succ k hk ih =>
    rw [Nat.pow_succ 2 k]
    have step : (k+1)^4 ≤ 2*k^4 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    omega

theorem logarithmic_cost (A : Nat) : ∃ N : Nat, ∀ n ≥ N, (A*(n.log2+1))^2 ≤ n := by
  let N := 2^(2*A+16)
  refine ⟨N,?_⟩
  intro n hn
  have pos : 0<n := (Nat.two_pow_pos _).trans_le hn
  have lower : 2*A+16 ≤ n.log2 := (Nat.le_log2 pos.ne').mpr hn
  let k := n.log2
  have bound := fourth_power k (by dsimp [k]; omega)
  have prod : A*(k+1) ≤ k^2 := by
    have ka : 2*A ≤ k := by dsimp [k]; omega
    have p := Nat.mul_le_mul_left k ka
    have q := Nat.mul_le_mul_right A (show 1≤k by dsimp [k]; omega)
    nlinarith
  have cap := Nat.pow_le_pow_left prod 2
  have canon : (k^2)^2=k^4 := by ring
  rw [canon] at cap
  exact cap.trans (bound.trans (Nat.log2_self_le pos.ne'))

private noncomputable def credit (n : Nat) : ℝ := n+1-Real.sqrt n

private theorem credit_bounds (n : Nat) : 1/2 ≤ credit n ∧ credit n ≤ n+1 := by
  have sq := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have pos := Real.sqrt_nonneg (n:ℝ)
  dsimp [credit]
  constructor
  · nlinarith [sq_nonneg (Real.sqrt (n:ℝ)-1)]
  · linarith

private theorem total_credit (p : List Nat) :
    (p.map credit).sum = (p.sum:ℝ)+p.length-(p.map (fun x : Nat => Real.sqrt (x:ℝ))).sum := by
  induction p with
  | nil => simp
  | cons x p ih => simp [credit,ih]; ring

private theorem small_piece {m n : Nat} (cap : 5*m≤4*n) :
    (m:ℝ) ≤ (9/10)*Real.sqrt (n:ℝ)*Real.sqrt (m:ℝ) := by
  have cm : (5:ℝ)*m≤4*n := by exact_mod_cast cap
  have sm := Real.sq_sqrt (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  have sn := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have pm := Real.sqrt_nonneg (m:ℝ)
  have pn := Real.sqrt_nonneg (n:ℝ)
  have lim : 10*Real.sqrt (m:ℝ) ≤ 9*Real.sqrt (n:ℝ) := by
    by_contra! gt
    nlinarith [mul_pos (sub_pos.mpr gt) (by linarith : 0 < 10*Real.sqrt (m:ℝ)+9*Real.sqrt (n:ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.mpr lim) pm]

private theorem piece_sum (n : Nat) (p : List Nat) (cap : ∀ m ∈ p, 5*m≤4*n) :
    (p.sum:ℝ) ≤ (9/10)*Real.sqrt (n:ℝ)*(p.map (fun x : Nat => Real.sqrt (x:ℝ))).sum := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have a := small_piece (cap x (by simp))
    have b := ih (by intro m hm; exact cap m (by simp [hm]))
    simp only [List.sum_cons,Nat.cast_add,List.map_cons,mul_add]
    linarith

/-- The number of pieces and the excess total length are logarithmic,
and every piece has at most four fifths of the original number of sides. -/
def Cut (C n : Nat) (p : List Nat) : Prop :=
  p.length ≤ C*(n.log2+1) ∧ n ≤ p.sum ∧ p.sum ≤ n+C*(n.log2+1) ∧ ∀ m ∈ p, 5*m≤4*n

private theorem pays (C n : Nat) (pos : 0<n) (budget : ((18*C)*(n.log2+1))^2 ≤ n) (p : List Nat)
    (cut : Cut C n p) : (p.map credit).sum ≤ credit n := by
  obtain ⟨count,low,high,sizes⟩ := cut
  have pu := piece_sum n p sizes
  have rt := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have rp := Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast pos)
  have low' : (n:ℝ) ≤ (p.sum:ℝ) := by exact_mod_cast low
  have mass : Real.sqrt (n:ℝ) ≤ (9/10)*(p.map (fun x : Nat => Real.sqrt (x:ℝ))).sum := by
    apply le_of_mul_le_mul_left (a := Real.sqrt (n:ℝ)) _ rp
    nlinarith
  let t := C*(n.log2+1)
  have ce : (p.length:ℝ) ≤ t := by exact_mod_cast count
  have pe : (p.sum:ℝ) ≤ n+(t:ℝ) := by exact_mod_cast high
  have na : (18*t)^2 ≤ n := by simpa [t,Nat.mul_assoc] using budget
  have sq : (18*(t:ℝ))^2 ≤ n := by exact_mod_cast na
  have small : 18*(t:ℝ) ≤ Real.sqrt n := by
    by_contra! gt
    nlinarith [mul_pos (sub_pos.mpr gt) (by positivity : 0 < 18*(t:ℝ)+Real.sqrt n)]
  rw [total_credit]
  dsimp [credit]
  linarith

theorem linear (f : Nat → Nat) (C base : Nat)
    (cut : ∀ n > base, ∃ p : List Nat, Cut C n p ∧ f n ≤ (p.map f).sum) :
    ∃ D : Nat, ∀ n, f n ≤ D*(n+1) := by
  classical
  obtain ⟨N,cheap⟩ := logarithmic_cost (18*C)
  let L := max N base
  let D := 2*(Finset.range (L+1)).sup f+1
  have posD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have ind (n : Nat) : (f n:ℝ) ≤ (D:ℝ)*credit n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases little : n ≤ L
      · have cap : f n ≤ (Finset.range (L+1)).sup f := Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega))
        have nat_ : 2*f n ≤ D := by dsimp [D]; omega
        have real_ : 2*(f n:ℝ) ≤ D := by exact_mod_cast nat_
        nlinarith [mul_nonneg posD (sub_nonneg.mpr (credit_bounds n).1)]
      · have nb : base<n := by dsimp [L] at little; omega
        obtain ⟨p,split_,sum⟩ := cut n nb
        have h (a) (mem : a ∈ p) : (f a:ℝ) ≤ (D:ℝ)*credit a := ih a (by have := split_.2.2.2 a mem; omega)
        have combine (s : List Nat) (local_ : ∀ a ∈ s, (f a:ℝ) ≤ (D:ℝ)*credit a) :
            ((s.map f).sum:ℝ) ≤ (D:ℝ)*(s.map credit).sum := by
          induction s with
          | nil => simp
          | cons a s is_ =>
            have first := local_ a (by simp)
            have rest := is_ (fun a mem => local_ a (by simp [mem]))
            simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
            linarith
        have real_ : (f n:ℝ) ≤ ((p.map f).sum:ℝ) := by exact_mod_cast sum
        exact real_.trans ((combine p h).trans (mul_le_mul_of_nonneg_left
          (pays C n (by omega) (cheap n (by dsimp [L] at little; omega)) p split_) posD))
  refine ⟨D,fun n => ?_⟩
  exact_mod_cast (ind n).trans (mul_le_mul_of_nonneg_left (credit_bounds n).2 posD)

#print axioms linear
end WellNestedWordProblem.CubicalGeometry.Polygon
