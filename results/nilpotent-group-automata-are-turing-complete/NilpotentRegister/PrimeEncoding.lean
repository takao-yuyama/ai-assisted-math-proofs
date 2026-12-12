import NilpotentRegister.NatCounters
import NilpotentRegister.TwoCounters
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Nth

/-! Encode any finite family of natural counters in the exponents of distinct primes. -/

namespace NilpotentRegister
namespace PrimeEncoding

open Program Function
open RegularExpression (char)

variable {K : Type} [Fintype K]

noncomputable def prime (i : K) : ℕ :=
  Nat.nth Nat.Prime (Fintype.equivFin K i)

theorem prime_prime (i : K) : (prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem prime_injective : Injective (prime (K := K)) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin K).injective)

noncomputable def encode (s : NatCounters.Store K) : ℕ :=
  ∏ i, prime i ^ s i

theorem encode_pos (s : NatCounters.Store K) : 0 < encode s :=
  Finset.prod_pos fun i _ => pow_pos (prime_prime i).pos _

@[simp] theorem encode_zero : encode (fun _ : K => 0) = 1 := by
  simp [encode]

theorem factorization_encode (s : NatCounters.Store K) (i : K) :
    (encode s).factorization (prime i) = s i := by
  unfold encode
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (prime_prime j).ne_zero),
    Finset.sum_eq_single i]
  · exact Nat.factorization_pow_self (prime_prime i)
  · intro j _ h
    rw [(prime_prime j).factorization_pow]
    simp [prime_injective.ne h]
  · simp

theorem encode_injective : Injective (encode (K := K)) := by
  intro s t h
  funext i
  simpa only [factorization_encode] using congrArg (fun n : ℕ => n.factorization (prime i)) h

theorem encode_update_add [DecidableEq K] (s : NatCounters.Store K) (i : K) (n : ℕ) :
    encode (update s i (s i + n)) = prime i ^ n * encode s := by
  classical
  unfold encode
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => prime j ^ s j) (Finset.mem_univ i)]
  simp only [update_self, pow_add]
  have h :
      ∏ j ∈ Finset.univ.erase i, prime j ^ update s i (s i + n) j =
        ∏ j ∈ Finset.univ.erase i, prime j ^ s j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  ac_rfl

theorem dvd_encode_iff (s : NatCounters.Store K) (i : K) :
    prime i ∣ encode s ↔ s i ≠ 0 := by
  have h := Nat.factorization_eq_zero_iff (encode s) (prime i)
  rw [factorization_encode] at h
  simpa [(prime_prime i), (encode_pos s).ne', not_iff_comm] using not_congr h.symm

noncomputable def encodeStore (s : NatCounters.Store K) : TwoCounters.Store :=
  (encode s, 0)

theorem encodeStore_injective : Injective (encodeStore (K := K)) := by
  intro x y eq
  apply encode_injective
  have h : (encode x : ℤ) = (encode y : ℤ) := congrArg Prod.fst eq
  exact_mod_cast h

noncomputable def compileOp : NatCounters.Op K → Code TwoCounters.Op
  | .add i n => TwoCounters.affine (prime i ^ n) 0 1 0
  | .sub i n => TwoCounters.affine 1 0 (prime i ^ n) 0
  | .test i =>
    choose (fun r => TwoCounters.affine 1 0 (prime i) (r + 1) *
      TwoCounters.affine (prime i) (r + 1) 1 0) (List.range (prime i - 1))

variable [DecidableEq K]

theorem eval_compileOp (op : NatCounters.Op K) :
    Simulates encodeStore (NatCounters.Step op) (TwoCounters.Eval (compileOp op)) := by
  intro s t
  cases op with
  | add i n =>
    simp [compileOp, encodeStore, TwoCounters.eval_affine, NatCounters.Step, encode_update_add,
      eq_comm]
  | sub i n =>
    simp only [compileOp, encodeStore, TwoCounters.eval_affine, one_mul, add_zero,
      NatCounters.Step]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hpow : 0 < prime i ^ n := pow_pos (prime_prime i).pos _
      have hyPos : y ≠ 0 := by rintro rfl; simp [(encode_pos s).ne'] at hy
      have hfac := congrArg (fun v : ℕ => v.factorization (prime i)) hy
      rw [factorization_encode, Nat.factorization_mul hpow.ne' hyPos, Finsupp.add_apply,
        Nat.factorization_pow_self (prime_prime i)] at hfac
      have hn : n ≤ s i := by omega
      have hs : update (update s i (s i - n)) i (update s i (s i - n) i + n) = s := by
        rw [update_self, Nat.sub_add_cancel hn, update_idem, update_eq_self]
      have he := encode_update_add (update s i (s i - n)) i n
      rw [hs, hy] at he
      have hy' := Nat.eq_of_mul_eq_mul_left hpow he
      exact ⟨_, ⟨hn, rfl⟩, by rw [← hy']⟩
    · rintro ⟨u, ⟨hn, rfl⟩, rfl⟩
      refine ⟨encode (update s i (s i - n)), ?_, rfl⟩
      rw [← encode_update_add, update_self, Nat.sub_add_cancel hn, update_idem, update_eq_self]
  | test i =>
    refine (eval_choose TwoCounters.Step _ _).trans ?_
    constructor
    · rintro ⟨r, hr, v, h₁, h₂⟩
      obtain ⟨y, hy, rfl⟩ := (TwoCounters.eval_affine 1 0 (prime i) (r + 1) (encode s) v).mp h₁
      obtain ⟨z, hz, rfl⟩ := (TwoCounters.eval_affine (prime i) (r + 1) 1 0 y t).mp h₂
      simp only [one_mul, add_zero] at hy hz
      have hnot : ¬ prime i ∣ encode s := by
        rw [hy, ← Nat.dvd_add_iff_right (dvd_mul_right (prime i) y)]
        intro hd
        have hle := Nat.le_of_dvd (Nat.succ_pos r) hd
        have hlt := List.mem_range.mp hr
        omega
      exact ⟨s, ⟨by simpa [dvd_encode_iff] using hnot, rfl⟩, by
        simp only [encodeStore]; rw [← hz, ← hy]⟩
    · rintro ⟨u, ⟨hi, hu⟩, he⟩
      change u = s at hu
      subst u
      subst t
      let r := encode s % prime i
      have hpos : r ≠ 0 := by
        intro hr
        exact ((dvd_encode_iff s i).mp (Nat.dvd_of_mod_eq_zero hr)) hi
      have hlt : r < prime i := Nat.mod_lt _ (prime_prime i).pos
      have heq : encode s = prime i * (encode s / prime i) + r := by
        simpa [r, add_comm] using (Nat.mod_add_div (encode s) (prime i)).symm
      refine ⟨r - 1, List.mem_range.mpr (by omega), ((↑(encode s / prime i) : ℤ), 0), ?_, ?_⟩
      · apply (TwoCounters.eval_affine 1 0 _ _ _ _).mpr
        exact ⟨encode s / prime i, by simp [Nat.sub_add_cancel (by omega : 1 ≤ r), ← heq], rfl⟩
      · apply (TwoCounters.eval_affine _ _ 1 0 (encode s / prime i) _).mpr
        exact ⟨encode s, by simp [Nat.sub_add_cancel (by omega : 1 ≤ r), ← heq], rfl⟩

noncomputable def compile (p : Code (Option Alphabet × NatCounters.Op K)) :
    Code (Option Alphabet × TwoCounters.Op) :=
  subst (fun (label, op) => char (label, TwoCounters.Op.add 0 0) * silent (compileOp op)) p

theorem eval_compile (p : Code (Option Alphabet × NatCounters.Op K)) :
    Simulates (fun x => (x.1, encodeStore x.2)) (Program.Eval (Labeled NatCounters.Step) p)
      (Program.Eval (Labeled TwoCounters.Step) (compile p)) := by
  apply eval_subst
  rintro ⟨label, op⟩
  exact (eval_compileOp op).with_input (by intro x y; simp [TwoCounters.Step, eq_comm]) label

end PrimeEncoding
end NilpotentRegister
