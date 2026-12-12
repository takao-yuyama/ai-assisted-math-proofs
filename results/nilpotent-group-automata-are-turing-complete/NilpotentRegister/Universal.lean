import NilpotentRegister.InputCode
import NilpotentRegister.Stacks

/-! A counter program for each recursively enumerable language on a finite alphabet. -/

namespace NilpotentRegister
namespace Universal

open Turing Turing.PartrecToTM2 Relation
open Program
open Function (update update_self update_idem)
open RegularExpression (char)

private instance : Fintype K' :=
  Fintype.ofList [.main, .rev, .aux, .stack] (by intro k; cases k <;> simp)

private abbrev Reg := Stacks.Counter K'
private abbrev Store := Stacks.Store K'
private abbrev StacksData := K' → List Γ'
private abbrev WordCode (Alphabet : Type) := Code (Option Alphabet × NatCounters.Op Reg)
private abbrev WordEval {Alphabet : Type} :=
  Eval (Labeled (NatCounters.Step (K := Reg)) (Alphabet := Alphabet))

private theorem trList_append (l m : List ℕ) : trList (l ++ m) = trList l ++ trList m := by
  induction l <;> simp [*, List.append_assoc]

private noncomputable def readChar [Encodable Alphabet] (a : Alphabet) : WordCode Alphabet :=
  char (some a, NatCounters.Op.add .scratch 0) *
    silent (Stacks.pushList K'.main (trList [InputCode.token a]))

private theorem eval_readChar [Encodable Alphabet] (a : Alphabet) (w : List Alphabet)
    (pc : ℕ) (s : StacksData) (t : List Alphabet × Store) :
    WordEval (readChar a) (w, Stacks.encode pc s) t ↔
      ∃ v, w = a :: v ∧
        t = (v, Stacks.encode pc (update s K'.main (trList [InputCode.token a] ++ s K'.main))) := by
  have hnop (x y : Store) :
      NatCounters.Step (.add .scratch 0) x y ↔ y = x := by
    simp [NatCounters.Step, Function.update_eq_self]
  constructor
  · rintro ⟨⟨v, x⟩, ⟨hr, hx⟩, ht⟩
    obtain rfl := (hnop _ _).mp hx
    obtain ⟨hv, he⟩ := (eval_silent _ _ _ _ _).mp ht
    exact ⟨v, hr.symm, Prod.ext hv ((Stacks.eval_pushList _ _ _ _ _).mp he)⟩
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨(v, Stacks.encode pc s), ⟨rfl, (hnop _ _).mpr rfl⟩,
      (eval_silent _ _ _ _ _).mpr ⟨rfl, (Stacks.eval_pushList _ _ _ _ _).mpr rfl⟩⟩

private noncomputable def readWord [Fintype Alphabet] [Encodable Alphabet] : WordCode Alphabet :=
  (choose readChar (Finset.univ.toList : List Alphabet)).star

private theorem eval_readWord [Fintype Alphabet] [Encodable Alphabet] (w : List Alphabet)
    (pc : ℕ) (s : StacksData) (t : List Alphabet × Store) :
    WordEval readWord (w, Stacks.encode pc s) t ↔
      ∃ p v, w = p ++ v ∧
        t = (v, Stacks.encode pc (update s K'.main (trList (p.reverse.map InputCode.token) ++ s K'.main))) := by
  have hchoice (a : Alphabet) (u v : List Alphabet × Store)
      (h : WordEval (readChar a) u v) :
      WordEval (choose readChar (Finset.univ.toList : List Alphabet)) u v :=
    (eval_choose _ _ _).mpr ⟨a, by simp, h⟩
  constructor
  · intro h
    change ReflTransGen (WordEval (choose readChar (Finset.univ.toList : List Alphabet)))
      (w, Stacks.encode pc s) t at h
    induction h with
    | refl => exact ⟨[], w, rfl, by simp [Function.update_eq_self]⟩
    | tail _ ht ih =>
      obtain ⟨p, v, hw, rfl⟩ := ih
      obtain ⟨a, _, ha⟩ := (eval_choose _ _ _).mp ht
      obtain ⟨u, rfl, rfl⟩ := (eval_readChar _ _ _ _ _).mp ha
      exact ⟨p ++ [a], u, by simpa using hw, by
        simp [update_idem, update_self, List.append_assoc]⟩
  · rintro ⟨p, v, rfl, rfl⟩
    change ReflTransGen (WordEval (choose readChar (Finset.univ.toList : List Alphabet))) _ _
    induction p generalizing s with
    | nil => simpa [Function.update_eq_self] using
        (ReflTransGen.refl (r := WordEval (choose readChar (Finset.univ.toList : List Alphabet)))
          (a := (v, Stacks.encode pc s)))
    | cons a p ih =>
      let s' := update s K'.main (trList [InputCode.token a] ++ s K'.main)
      have hstep := hchoice a (a :: (p ++ v), Stacks.encode pc s) (p ++ v, Stacks.encode pc s')
        ((eval_readChar _ _ _ _ _).mpr ⟨_, rfl, rfl⟩)
      have hrun := (ih s').head hstep
      simpa [s', List.reverse_cons, trList_append, update_idem, update_self, List.append_assoc] using hrun

private noncomputable def setup (c : ToPartrec.Code) : Stacks.Instr K' :=
  Stacks.push K'.main Γ'.cons *
    char (NatCounters.Op.add .control
      (Stacks.controlId (codeSupp c .halt) (some (trNormal c .halt)) (none : Option Γ')))

private noncomputable def finish : Stacks.Instr K' :=
  char (NatCounters.Op.test .control) * NatCounters.clearMany (Finset.univ.toList : List Reg)

private abbrev startStacks (l : List ℕ) : StacksData :=
  update (fun _ => []) K'.main (trList l)

private theorem eval_setup (c : ToPartrec.Code) (l : List ℕ) (t : Store) :
    NatCounters.Eval (setup c) (Stacks.encode 0 (startStacks l)) t ↔
      t = Stacks.encodeCfg (codeSupp c .halt) (init c (0 :: l)) := by
  have hs : update (startStacks l) K'.main (Γ'.cons :: (startStacks l) K'.main) =
      (init c (0 :: l)).stk := by
    funext k
    cases k <;> simp [startStacks, update, init, K'.elim]
  have hin := Stacks.eval_push K'.main Γ'.cons 0 (startStacks l)
  simp only [setup, eval_mul, hin, exists_eq_left, eval_char, NatCounters.Step,
    Stacks.encode_control, zero_add, Stacks.encode_update_control, hs, Stacks.encodeCfg]
  rfl

private theorem eval_finish (s t : Store) :
    NatCounters.Eval finish s t ↔ s .control = 0 ∧ t = fun _ => 0 := by
  constructor
  · rintro ⟨u, ⟨hs, rfl⟩, ht⟩
    exact ⟨hs, funext fun i => by simpa using (NatCounters.eval_clearMany _ _ _).mp ht i⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨s, ⟨hs, rfl⟩, (NatCounters.eval_clearMany _ _ _).mpr (by simp)⟩

private noncomputable def compute (c : ToPartrec.Code) : Stacks.Instr K' :=
  setup c * (Stacks.machineStep tr (codeSupp c .halt)).star * finish

private theorem eval_compute (c : ToPartrec.Code) (l : List ℕ) :
    NatCounters.Eval (compute c) (Stacks.encode 0 (startStacks l)) (fun _ => 0) ↔
      (c.eval (0 :: l)).Dom := by
  let support := codeSupp c .halt
  let start := init c (0 :: l)
  let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hM : TM2.Supports tr support := tr_supports c .halt
  have hs : start.l ∈ support.insertNone := Finset.some_mem_insertNone.mpr hM.1
  have loop (t : Store) :=
    Stacks.eval_machineLoop tr support hM start hs t
  have haltCond (d : Cfg') : TM2.step tr d = none ↔ d.l = none := by
    rcases d with ⟨(_ | q), v, s⟩ <;> simp [TM2.step]
  have hdom : (c.eval (0 :: l)).Dom ↔ ∃ d : Cfg', TM2.Reaches tr start d ∧ d.l = none := by
    have heq := tr_eval c (0 :: l)
    change StateTransition.eval (TM2.step tr) start = _ at heq
    rw [← show (StateTransition.eval (TM2.step tr) start).Dom = (c.eval (0 :: l)).Dom from
      congrArg Part.Dom heq]
    exact Part.dom_iff_mem.trans (exists_congr fun d =>
      StateTransition.mem_eval.trans (and_congr_right fun _ => haltCond d))
  have bounded (d : Cfg') (hd : TM2.Reaches tr start d) : d.l ∈ support.insertNone := by
    induction hd with
    | refl => exact hs
    | tail _ h ih => exact TM2.step_supports tr hM h ih
  rw [hdom]
  constructor
  · rintro ⟨v, ⟨u, hu, hv⟩, hfin⟩
    obtain rfl := (eval_setup _ _ _).mp hu
    obtain ⟨d, hd, rfl⟩ := (loop _).mp hv
    exact ⟨d, hd, (Stacks.encodeCfg_control_eq_zero_iff _ _ (bounded _ hd)).mp
      ((eval_finish _ _).mp hfin).1⟩
  · rintro ⟨d, hd, halt⟩
    exact ⟨_, ⟨_, (eval_setup _ _ _).mpr rfl, (loop _).mpr ⟨d, hd, rfl⟩⟩,
      (eval_finish _ _).mpr
        ⟨(Stacks.encodeCfg_control_eq_zero_iff _ _ (bounded _ hd)).mpr halt, rfl⟩⟩

/-- Every Mathlib recursively enumerable language on a finite alphabet is recognized by
a finite program with a finite number of natural counters. -/
theorem exists_counter_program {Alphabet : Type} [Fintype Alphabet] [Primcodable Alphabet]
    {L : Language Alphabet}
    (hL : REPred fun w => w ∈ L) :
    ∃ (K : Type) (_ : Fintype K) (d : DecidableEq K) (p : Code (Option Alphabet × NatCounters.Op K)),
      ∀ w, Eval (Labeled (@NatCounters.Step K d)) p (w, fun _ => 0) ([], fun _ => 0) ↔ w ∈ L := by
  obtain ⟨c, hc⟩ := InputCode.exists_code hL
  refine ⟨Reg, inferInstance, inferInstance, readWord (Alphabet := Alphabet) * silent (compute c),
    fun w => ?_⟩
  constructor
  · rintro ⟨⟨v, s⟩, hr, ht⟩
    rw [← Stacks.encode_nil (K := K') (Γ := Γ')] at hr
    obtain ⟨p, u, hw, he⟩ := (eval_readWord _ _ _ _).mp hr
    cases he
    obtain ⟨rfl, hCompute⟩ := (eval_silent _ _ _ _ _).mp ht
    simp only [List.append_nil] at hw
    subst p
    apply (hc w).mp
    apply (eval_compute c _).mp
    simpa [startStacks] using hCompute
  · intro hw
    let l := w.reverse.map InputCode.token
    refine ⟨([], Stacks.encode 0 (startStacks l)), ?_, (eval_silent _ _ _ _ _).mpr
      ⟨rfl, (eval_compute c l).mpr ((hc w).mpr hw)⟩⟩
    rw [← Stacks.encode_nil (K := K') (Γ := Γ')]
    exact (eval_readWord _ _ _ _).mpr ⟨w, [], by simp, by simp [l, startStacks]⟩

end Universal
end NilpotentRegister
