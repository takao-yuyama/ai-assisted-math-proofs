import NilpotentRegister.Program
import Mathlib.Tactic

/-! Two signed counters with fixed translations and zero tests. -/

namespace NilpotentRegister
namespace TwoCounters

open RegularExpression (char)
open Program Relation

inductive Op
  | add (a b : ℤ)
  | testFst
  | testSnd

abbrev Store := ℤ × ℤ

def Step : Op → Rel Store
  | .add a b => fun s t => t = (s.1 + a, s.2 + b)
  | .testFst => fun s t => s.1 = 0 ∧ t = s
  | .testSnd => fun s t => s.2 = 0 ∧ t = s

abbrev Eval := Program.Eval Step

theorem eval_repeat_add (a b : ℤ) (s t : Store) :
    Eval (.star (char (Op.add a b))) s t ↔
      ∃ n : ℕ, t = (s.1 + n * a, s.2 + n * b) := by
  change ReflTransGen (Step (.add a b)) s t ↔ _
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ h ih =>
      obtain ⟨n, rfl⟩ := ih
      change _ = _ at h
      refine ⟨n + 1, ?_⟩
      rw [h]
      simp only [Nat.cast_succ, Prod.mk.injEq]
      constructor <;> ring
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => simpa using (ReflTransGen.refl (r := Step (.add a b)) (a := s))
    | succ n ih =>
      apply ih.tail
      change (_, _) = (_, _)
      simp only [Nat.cast_succ, Prod.mk.injEq]
      constructor <;> ring

/-- A finite program realizing a*x + b = c*y + d for natural boundary values x and y. -/
def affine (a b c d : ℕ) : Code Op :=
  (char (Op.add (-1) a)).star * char Op.testFst * char (Op.add 0 ((b : ℤ) - d)) *
    (char (Op.add 1 (-(c : ℤ)))).star * char Op.testSnd

theorem eval_affine (a b c d x : ℕ) (t : Store) :
    Eval (affine a b c d) (x, 0) t ↔
      ∃ y : ℕ, a * x + b = c * y + d ∧ t = ((y : ℤ), 0) := by
  have hfirst (v : Store) :
      Eval ((char (Op.add (-1) a)).star * char Op.testFst * char (Op.add 0 ((b : ℤ) - d)))
        (x, 0) v ↔ v = (0, (a : ℤ) * x + b - d) := by
    simp only [eval_mul, eval_repeat_add, eval_char, Step, mul_neg, mul_one, zero_add,
      mul_comm (b := (a : ℤ))]
    constructor
    · rintro ⟨u, ⟨u', ⟨n, rfl⟩, hz, rfl⟩, rfl⟩
      simp only at hz ⊢
      have hnx : (n : ℤ) = x := by omega
      rw [hnx]
      simp [sub_eq_add_neg, add_assoc]
    · rintro rfl
      refine ⟨_, ⟨_, ⟨x, rfl⟩, by simp, rfl⟩, ?_⟩
      simp [sub_eq_add_neg, add_assoc]
  constructor
  · rintro ⟨v, ⟨u, hu, hv⟩, hz, rfl⟩
    obtain rfl := (hfirst u).mp hu
    obtain ⟨n, rfl⟩ := (eval_repeat_add 1 (-(c : ℤ)) _ _).mp hv
    change _ = 0 at hz
    simp only [mul_one, zero_add, mul_neg] at hz ⊢
    have heq : (a : ℤ) * x + b = (c : ℤ) * n + d := by linarith
    refine ⟨n, by exact_mod_cast heq, ?_⟩
    simp [hz]
  · rintro ⟨n, hn, rfl⟩
    have heq : (a : ℤ) * x + b = (c : ℤ) * n + d := by exact_mod_cast hn
    refine ⟨((n : ℤ), 0), ⟨_, (hfirst _).mpr rfl, ?_⟩, rfl, rfl⟩
    apply (eval_repeat_add 1 (-(c : ℤ)) _ _).mpr
    refine ⟨n, ?_⟩
    simp only [mul_one, zero_add, mul_neg, Prod.mk.injEq, true_and]
    linarith

end TwoCounters
end NilpotentRegister
