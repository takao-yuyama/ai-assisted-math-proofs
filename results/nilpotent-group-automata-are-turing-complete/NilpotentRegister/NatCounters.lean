import NilpotentRegister.Program
import Mathlib.Tactic

/-! Finite families of natural counters and their arithmetic subroutines. -/

namespace NilpotentRegister
namespace NatCounters

open RegularExpression (char)
open Program Relation Function

inductive Op (K : Type)
  | add (i : K) (n : ℕ)
  | sub (i : K) (n : ℕ)
  | test (i : K)

abbrev Store (K : Type) := K → ℕ

variable {K : Type} [DecidableEq K]

def Step : Op K → Rel (Store K)
  | .add i n => fun s t => t = update s i (s i + n)
  | .sub i n => fun s t => n ≤ s i ∧ t = update s i (s i - n)
  | .test i => fun s t => s i = 0 ∧ t = s

abbrev Eval := Program.Eval (Step (K := K))

def transfer (i j : K) (a b : ℕ) : Code (Op K) :=
  (char (Op.sub i a) * char (Op.add j b)).star

theorem eval_transfer {i j : K} (hij : i ≠ j) (a b : ℕ) (s t : Store K) :
    Eval (transfer i j a b) s t ↔
      ∃ n : ℕ, a * n ≤ s i ∧ t = update (update s i (s i - a * n)) j (s j + b * n) := by
  simp only [transfer, eval_star]
  have one (u v : Store K) :
      Eval (char (Op.sub i a) * char (Op.add j b)) u v ↔
        a ≤ u i ∧ v = update (update u i (u i - a)) j (u j + b) := by
    simp [Step, hij.symm, and_assoc]
  have two (s : Store K) (x y x' y' : ℕ) :
      update (update (update (update s i x) j y) i x') j y' =
        update (update s i x') j y' := by
    ext k
    by_cases hkj : k = j
    · simp [hkj]
    by_cases hki : k = i
    · simp [hki, hij]
    · simp [hki, hkj]
  constructor
  · intro path
    induction path with
    | refl =>
      exact ⟨0, by simp, by simp⟩
    | tail _ huv ih =>
      rcases ih with ⟨n, hn, rfl⟩
      rcases (one _ _).mp huv with ⟨hm, rfl⟩
      simp only [update_of_ne hij, update_self] at hm ⊢
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Nat.mul_succ]
        omega
      · rw [two, Nat.mul_succ, Nat.mul_succ, Nat.sub_sub, Nat.add_assoc]
  · rintro ⟨n, hn, rfl⟩
    induction n with
    | zero => simpa using (ReflTransGen.refl (r := Eval (char (Op.sub i a) * char (Op.add j b))) (a := s))
    | succ n ih =>
      have ha : a * n ≤ s i := by rw [Nat.mul_succ] at hn; omega
      apply (ih ha).tail
      apply (one _ _).mpr
      simp only [update_of_ne hij, update_self]
      refine ⟨by rw [Nat.mul_succ] at hn; omega, ?_⟩
      rw [two, Nat.mul_succ, Nat.mul_succ, Nat.sub_sub, Nat.add_assoc]

/-- Replace the first counter value x by any y satisfying a*x + b = c*y + d.
The scratch counter j is initially zero and returns to zero. -/
def affine (i j : K) (a b c d : ℕ) : Code (Op K) :=
  transfer i j 1 a * char (Op.test i) * char (Op.add j b) * char (Op.sub j d) *
    transfer j i c 1 * char (Op.test j)

theorem eval_affine {i j : K} (hij : i ≠ j) (a b c d : ℕ) {s t : Store K} (hs : s j = 0) :
    Eval (affine i j a b c d) s t ↔
      ∃ y : ℕ, a * s i + b = c * y + d ∧ t = update s i y := by
  have first (v : Store K) :
      Eval (transfer i j 1 a * char (Op.test i)) s v ↔
        v = update (update s i 0) j (a * s i) := by
    simp only [eval_mul, eval_transfer hij, eval_char, Step, one_mul, hs, zero_add]
    constructor
    · rintro ⟨u, ⟨n, hn, rfl⟩, hz, rfl⟩
      simp [hij] at hz
      have : n = s i := by omega
      simp [this]
    · rintro rfl
      exact ⟨_, ⟨s i, le_rfl, by simp⟩, by simp [hij], rfl⟩
  have middle (v : Store K) :
      Eval (transfer i j 1 a * char (Op.test i) * char (Op.add j b) * char (Op.sub j d)) s v ↔
        d ≤ a * s i + b ∧ v = update (update s i 0) j (a * s i + b - d) := by
    simp [first, Step]
  have finish (n : ℕ) :
      update (update (update (update s i 0) j (a * s i + b - d)) j 0) i n =
        update s i n := by
    ext k
    by_cases hki : k = i
    · simp [hki]
    by_cases hkj : k = j
    · simp [hkj, hij.symm, hs]
    · simp [hki, hkj]
  constructor
  · rintro ⟨v, ⟨u, hu, hv⟩, hz, rfl⟩
    obtain ⟨hd, rfl⟩ := (middle u).mp hu
    obtain ⟨n, hn, rfl⟩ := (eval_transfer hij.symm c 1 _ _).mp hv
    simp [hij.symm] at hz
    simp only [update_self] at hn
    have heq : a * s i + b = c * n + d := by omega
    refine ⟨n, heq, ?_⟩
    simpa only [update_of_ne hij, update_self, zero_add, one_mul, hz] using finish n
  · rintro ⟨n, hn, rfl⟩
    have hd : d ≤ a * s i + b := by omega
    have hc : a * s i + b - d = c * n := by omega
    refine ⟨update s i n, ⟨_, (middle _).mpr ⟨hd, rfl⟩, ?_⟩, by simp [hij.symm, hs], rfl⟩
    apply (eval_transfer hij.symm c 1 _ _).mpr
    refine ⟨n, by simp [hc], ?_⟩
    calc
      update s i n = update (update (update (update s i 0) j (a * s i + b - d)) j 0) i n :=
        (finish n).symm
      _ = _ := by simp [hij, hc]

/-- Clear a counter using only decrements and a zero test. -/
def clear (i : K) : Code (Op K) :=
  (char (Op.sub i 1)).star * char (Op.test i)

theorem eval_clear (i : K) (s t : Store K) :
    Eval (clear i) s t ↔ t = update s i 0 := by
  have loop : ∀ u, ReflTransGen (Step (.sub i 1)) s u ↔
      ∃ n : ℕ, n ≤ s i ∧ u = update s i (s i - n) := by
    intro u
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, by simp, by simp⟩
      | tail _ h ih =>
        obtain ⟨n, hn, rfl⟩ := ih
        rcases h with ⟨hm, rfl⟩
        simp at hm
        exact ⟨n + 1, by omega, by simp [Nat.sub_sub]⟩
    · rintro ⟨n, hn, rfl⟩
      induction n with
      | zero => simpa using (ReflTransGen.refl (a := s) (r := Step (.sub i 1)))
      | succ n ih =>
        apply (ih (by omega)).tail
        exact ⟨by simp; omega, by simp [Nat.sub_sub]⟩
  change (∃ u, ReflTransGen (Step (.sub i 1)) s u ∧ u i = 0 ∧ t = u) ↔ _
  simp only [loop]
  constructor
  · rintro ⟨u, ⟨n, _, rfl⟩, hz, rfl⟩
    simpa using congrArg (update s i) hz
  · rintro rfl
    exact ⟨_, ⟨s i, le_rfl, by simp⟩, by simp, rfl⟩

def clearMany : List K → Code (Op K)
  | [] => 1
  | i :: l => clear i * clearMany l

theorem eval_clearMany (l : List K) (s t : Store K) :
    Eval (clearMany l) s t ↔ ∀ i, t i = if i ∈ l then 0 else s i := by
  induction l generalizing s with
  | nil => simp [clearMany, funext_iff, eq_comm]
  | cons j l ih =>
    change (∃ u, Eval (clear j) s u ∧ Eval (clearMany l) u t) ↔ _
    simp only [eval_clear, exists_eq_left, ih, List.mem_cons]
    apply forall_congr'
    intro i
    by_cases h : i ∈ l
    · simp [h]
    · by_cases hi : i = j <;> simp [h, hi]

end NatCounters
end NilpotentRegister
