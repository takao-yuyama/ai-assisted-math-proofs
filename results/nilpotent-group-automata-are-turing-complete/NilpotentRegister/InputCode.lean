import Mathlib.Computability.RE
import Mathlib.Computability.Language
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Tactic

/-! Input encoding for Mathlib's partial-recursive evaluator. -/

namespace NilpotentRegister
namespace InputCode

open Turing.ToPartrec
open Encodable

set_option backward.isDefEq.respectTransparency false

/-- Positive tokens allow the evaluator to distinguish the end of the input list. -/
def token [Encodable Alphabet] (a : Alphabet) : ℕ := encode a + 1

private def pairStep (pairCode : Code) : Code :=
  (Code.case
    (Code.cons .zero' (Code.cons Code.head Code.nil))
    (Code.cons (Code.succ.comp Code.nil)
      (Code.cons
        (pairCode.comp (Code.cons Code.head (Code.cons (Code.head.comp .tail) Code.nil)))
        (Code.tail.comp (Code.tail.comp .tail))))).comp
    (Code.cons (Code.head.comp .tail) Code.id)

private theorem pairStep_nil (pairCode : Code) (n : ℕ) :
    (pairStep pairCode).eval [n] = Part.some [0, n] := by
  simp [pairStep, Part.bind_eq_bind, Part.bind_some, Part.pure_eq_some]

private theorem pairStep_cons {pairCode : Code}
    (hp : ∀ a b, pairCode.eval [a, b] = Part.some [Nat.pair a b + 1])
    (a n : ℕ) (ns : List ℕ) :
    (pairStep pairCode).eval (n :: (a + 1) :: ns) = Part.some (1 :: (Nat.pair a n + 1) :: ns) := by
  simp [pairStep, hp, Part.bind_eq_bind, Part.bind_some, Part.pure_eq_some]

private theorem eval_pack [Encodable Alphabet] {pairCode : Code}
    (hp : ∀ a b, pairCode.eval [a, b] = Part.some [Nat.pair a b + 1])
    (w : List Alphabet) (n : ℕ) :
    (Code.fix (pairStep pairCode)).eval (n :: w.map token) =
      Part.some [w.foldl (fun acc a => Nat.pair (encode a) acc + 1) n] := by
  induction w generalizing n with
  | nil =>
    apply Part.eq_some_iff.mpr
    rw [Code.fix_eval]
    apply PFun.mem_fix_iff.mpr
    exact Or.inl (by simp [pairStep_nil])
  | cons a w ih =>
    apply Part.eq_some_iff.mpr
    rw [Code.fix_eval]
    apply PFun.mem_fix_iff.mpr
    right
    refine ⟨(Nat.pair (encode a) n + 1) :: w.map token, ?_, ?_⟩
    · simp [token, pairStep_cons hp]
    · rw [← Code.fix_eval, ih]
      simp

private theorem fold_encode_reverse [Encodable Alphabet] (w : List Alphabet) :
    w.reverse.foldl (fun acc a => Nat.pair (encode a) acc + 1) 0 = encode w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.reverse_cons, ih, Nat.succ_eq_add_one]

/-- A code whose evaluator halts exactly on words in the given recursively enumerable language. -/
theorem exists_code [Primcodable Alphabet] {L : Language Alphabet}
    (hL : REPred fun w => w ∈ L) :
    ∃ c : Code, ∀ w, (c.eval (0 :: w.reverse.map token)).Dom ↔ w ∈ L := by
  let f : ℕ →. ℕ := fun n => Part.bind ((decode (α := List Alphabet) n : Option (List Alphabet)) :
      Part (List Alphabet)) fun w =>
    (Part.assert (w ∈ L) fun _ => Part.some ()).map encode
  have hf : Nat.Partrec f := hL
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf))
  have hpair : Partrec₂ (fun a b : ℕ => (Part.some (Nat.pair a b + 1))) := by
    exact (Primrec.succ.comp Primrec₂.natPair).to_comp.partrec.to₂
  obtain ⟨pairCode, hpairCode⟩ := Code.exists_code (Nat.Partrec'.part_iff₂.mpr hpair)
  have hb (a b : ℕ) : pairCode.eval [a, b] = Part.some [Nat.pair a b + 1] := by
    exact hpairCode (⟨[a, b], rfl⟩ : List.Vector ℕ 2)
  refine ⟨c.comp (Code.fix (pairStep pairCode)), fun w => ?_⟩
  rw [Code.comp_eval]
  change (((Code.fix (pairStep pairCode)).eval (0 :: w.reverse.map token)).bind c.eval).Dom ↔ _
  rw [eval_pack hb, fold_encode_reverse, Part.bind_some]
  have hc' : c.eval [encode w] = (f (encode w)).map (fun n => [n]) :=
    hc (⟨[encode w], rfl⟩ : List.Vector ℕ 1)
  rw [hc']
  simp [f, Part.assert]

end InputCode
end NilpotentRegister
