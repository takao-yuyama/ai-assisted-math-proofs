import NilpotentRegister.NatCounters
import Mathlib.Computability.TuringMachine.StackTuringMachine

/-! Encode stacks as natural counters, using nonzero digits for stack symbols. -/

namespace NilpotentRegister
namespace Stacks

open Program Relation Function Turing
open RegularExpression (char)

inductive Counter (K : Type)
  | control
  | scratch
  | stack (k : K)
  deriving DecidableEq, Fintype

variable {K Γ Λ V : Type} [DecidableEq K] [Fintype Γ]

abbrev Store (K : Type) := NatCounters.Store (Counter K)
abbrev Instr (K : Type) := Code (NatCounters.Op (Counter K))
abbrev Cfg (K Γ Λ V : Type) := TM2.Cfg (fun _ : K => Γ) Λ V

private def base (Γ : Type) [Fintype Γ] : ℕ := Fintype.card Γ + 1

private noncomputable def digit (a : Γ) : ℕ := (Fintype.equivFin Γ a).val + 1

private theorem digit_pos (a : Γ) : 0 < digit a := Nat.succ_pos _

private theorem digit_lt (a : Γ) : digit a < base Γ :=
  Nat.succ_lt_succ (Fintype.equivFin Γ a).isLt

private theorem digit_injective : Injective (digit (Γ := Γ)) :=
  Nat.succ_injective.comp (Fin.val_injective.comp (Fintype.equivFin Γ).injective)

noncomputable def encodeList : List Γ → ℕ
  | [] => 0
  | a :: l => base Γ * encodeList l + digit a

private theorem encodeList_eq_zero_iff (s : List Γ) : encodeList s = 0 ↔ s = [] := by
  cases s with
  | nil => simp [encodeList]
  | cons a s => simp [encodeList, (digit_pos a).ne']

private theorem encodeList_eq_mul_add_digit_iff (s : List Γ) (a : Γ) (n : ℕ) :
    encodeList s = base Γ * n + digit a ↔ ∃ l, s = a :: l ∧ n = encodeList l := by
  constructor
  · intro h
    cases s with
    | nil => have hp := digit_pos a; simp [encodeList] at h; omega
    | cons b l =>
      change base Γ * encodeList l + digit b = base Γ * n + digit a at h
      have hd : digit b = digit a := by
        have hm := congrArg (fun x : ℕ => x % base Γ) h
        simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (digit_lt a),
          Nat.mod_eq_of_lt (digit_lt b)] using hm
      obtain rfl := digit_injective hd
      have he : base Γ * encodeList l = base Γ * n := Nat.add_right_cancel h
      exact ⟨l, rfl, (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) he).symm⟩
  · rintro ⟨l, rfl, rfl⟩
    rfl

/-- Counter representation of a collection of stacks and a finite control identifier. -/
noncomputable def encode (pc : ℕ) (s : K → List Γ) : Store K
  | .control => pc
  | .scratch => 0
  | .stack k => encodeList (s k)

omit [DecidableEq K] in
@[simp] theorem encode_control (pc : ℕ) (s : K → List Γ) :
    encode pc s .control = pc := rfl

omit [DecidableEq K] in
@[simp] theorem encode_stack (pc : ℕ) (s : K → List Γ) (k : K) :
    encode pc s (.stack k) = encodeList (s k) := rfl

omit [DecidableEq K] in
@[simp] theorem encode_nil : encode (K := K) (Γ := Γ) 0 (fun _ => []) = fun _ => 0 := by
  funext i
  cases i <;> rfl

theorem encode_update_control (pc pc' : ℕ) (s : K → List Γ) :
    update (encode pc s) .control pc' = encode pc' s := by
  funext i
  cases i <;> simp [encode]

private theorem encode_update_stack (pc : ℕ) (s : K → List Γ) (k : K) (l : List Γ) :
    update (encode pc s) (.stack k) (encodeList l) = encode pc (update s k l) := by
  funext i
  cases i with
  | control => simp [encode]
  | scratch => simp [encode]
  | stack j =>
    by_cases h : j = k
    · simp [h, encode]
    · simp [h, encode]

noncomputable def push (k : K) (a : Γ) : Instr K :=
  NatCounters.affine (.stack k) .scratch (base Γ) (digit a) 1 0

theorem eval_push (k : K) (a : Γ) (pc : ℕ) (s : K → List Γ) (t : Store K) :
    NatCounters.Eval (push k a) (encode pc s) t ↔ t = encode pc (update s k (a :: s k)) := by
  refine (NatCounters.eval_affine (i := Counter.stack k) (j := Counter.scratch)
    (by simp) (base Γ) (digit a) 1 0 (s := encode pc s) (t := t) rfl).trans ?_
  simp [encode_update_stack, ← encodeList.eq_2]

/-- Pop with a specified result. A pop of an empty stack leaves it empty. -/
noncomputable def pop (k : K) (a : Option Γ) : Instr K :=
  match a with
  | none => char (NatCounters.Op.test (.stack k))
  | some a => NatCounters.affine (.stack k) .scratch 1 0 (base Γ) (digit a)

theorem eval_pop (k : K) (a : Option Γ) (pc : ℕ) (s : K → List Γ) (t : Store K) :
    NatCounters.Eval (pop k a) (encode pc s) t ↔
      a = (s k).head? ∧ t = encode pc (update s k (s k).tail) := by
  cases a with
  | none =>
    change (encodeList (s k) = 0 ∧ t = encode pc s) ↔ _
    rw [encodeList_eq_zero_iff]
    by_cases h : s k = []
    · have he : update s k [] = s := by rw [← h, update_eq_self]
      simp [h, he]
    · cases h' : s k <;> simp_all
  | some a =>
    refine (NatCounters.eval_affine (i := Counter.stack k) (j := Counter.scratch)
      (by simp) 1 0 (base Γ) (digit a) (s := encode pc s) (t := t) rfl).trans ?_
    simp only [encode_stack, one_mul, add_zero, encodeList_eq_mul_add_digit_iff]
    constructor
    · rintro ⟨n, ⟨l, h, rfl⟩, rfl⟩
      simp [h, encode_update_stack]
    · rcases h : s k with _ | ⟨b, l⟩
      · simp
      · rintro ⟨he, rfl⟩
        have : a = b := by simpa [h] using he
        subst b
        exact ⟨encodeList l, ⟨l, rfl, rfl⟩, (encode_update_stack pc s k l).symm⟩

noncomputable def peek (k : K) (a : Option Γ) : Instr K :=
  pop k a * a.elim 1 (push k)

theorem eval_peek (k : K) (a : Option Γ) (pc : ℕ) (s : K → List Γ) (t : Store K) :
    NatCounters.Eval (peek k a) (encode pc s) t ↔ a = (s k).head? ∧ t = encode pc s := by
  change (∃ u, NatCounters.Eval (pop k a) (encode pc s) u ∧
    NatCounters.Eval (a.elim 1 (push k)) u t) ↔ _
  cases a with
  | none =>
    simp [eval_pop]
    intro he
    cases h : s k with
    | nil =>
      have he' : update s k [] = s := by rw [← h, update_eq_self]
      simp [he']
    | cons b l => simp [h] at he
  | some a =>
    have hb (he : some a = (s k).head?) : a :: (s k).tail = s k := by
      cases h : s k <;> simp_all
    constructor
    · rintro ⟨u, hu, hv⟩
      obtain ⟨he, rfl⟩ := (eval_pop k _ pc s u).mp hu
      have ht := (eval_push k a _ _ _).mp hv
      simp [update_self, update_idem, hb he, update_eq_self] at ht
      exact ⟨he, ht⟩
    · rintro ⟨he, rfl⟩
      refine ⟨_, (eval_pop k _ pc s _).mpr ⟨he, rfl⟩, (eval_push k a _ _ _).mpr ?_⟩
      simp [update_self, update_idem, hb he, update_eq_self]

/-- Push a fixed string so its first letter becomes the new top of the stack. -/
noncomputable def pushList (k : K) : List Γ → Instr K
  | [] => 1
  | a :: l => pushList k l * push k a

theorem eval_pushList (k : K) (l : List Γ) (pc : ℕ) (s : K → List Γ) (t : Store K) :
    NatCounters.Eval (pushList k l) (encode pc s) t ↔
      t = encode pc (update s k (l ++ s k)) := by
  induction l generalizing t with
  | nil => simp [pushList, update_eq_self, eq_comm]
  | cons a l ih => simp [pushList, ih, eval_push, update_idem]

abbrev Stmt (K Γ Λ V : Type) := TM2.Stmt (fun _ : K => Γ) Λ V

/-- Execute a TM2 statement with known finite local store, starting with control counter zero. -/
noncomputable def stmtProgram (ctl : Option Λ → V → ℕ) :
    Stmt K Γ Λ V → V → Instr K
  | .push k f q, v => push k (f v) * stmtProgram ctl q v
  | .peek k f q, v => choose (fun a => peek k a * stmtProgram ctl q (f v a))
      (Finset.univ.toList : List (Option Γ))
  | .pop k f q, v => choose (fun a => pop k a * stmtProgram ctl q (f v a))
      (Finset.univ.toList : List (Option Γ))
  | .load f q, v => stmtProgram ctl q (f v)
  | .branch f q r, v => if f v then stmtProgram ctl q v else stmtProgram ctl r v
  | .goto f, v => char (NatCounters.Op.add (.control : Counter K) (ctl (some (f v)) v))
  | .halt, v => char (NatCounters.Op.add (.control : Counter K) (ctl none v))

theorem eval_stmtProgram (ctl : Option Λ → V → ℕ) (q : Stmt K Γ Λ V)
    (v : V) (s : K → List Γ) (t : Store K) :
    NatCounters.Eval (stmtProgram ctl q v) (encode 0 s) t ↔
      let z := TM2.stepAux q v s
      t = encode (ctl z.l z.var) z.stk := by
  induction q generalizing v s with
  | push k f q ih => simp [stmtProgram, eval_push, ih]
  | peek k f q ih => simp [stmtProgram, eval_peek, ih]
  | pop k f q ih => simp [stmtProgram, eval_pop, ih]
  | load f q ih => simp [stmtProgram, ih]
  | branch f q r ih ih' => cases h : f v <;> simp [stmtProgram, h, ih, ih']
  | goto f => simp [stmtProgram, NatCounters.Step, encode_update_control]
  | halt => simp [stmtProgram, NatCounters.Step, encode_update_control]

section
variable [DecidableEq Λ] [Fintype V]

/-- Halt has identifier zero. A supported nonhalting label and its local store have a positive
identifier, unique among the supported pairs. -/
noncomputable def controlId (support : Finset Λ) (label : Option Λ) (v : V) : ℕ :=
  match label with
  | none => 0
  | some q =>
    if h : q ∈ support then
      (Fintype.equivFin ({q // q ∈ support} × V) (⟨q, h⟩, v)).val + 1
    else 0

private theorem controlId_pos {support : Finset Λ} {q : Λ} (hq : q ∈ support) (v : V) :
    0 < controlId support (some q) v := by
  simp [controlId, hq]

private theorem controlId_inj {support : Finset Λ} {q r : Λ} {v w : V}
    (hq : q ∈ support) (hr : r ∈ support) :
    controlId support (some q) v = controlId support (some r) w ↔ q = r ∧ v = w := by
  simp [controlId, hq, hr, Fin.val_inj]

private noncomputable def checkControl (n : ℕ) : Instr K :=
  char (NatCounters.Op.sub (.control : Counter K) n) * char (NatCounters.Op.test .control)

private theorem eval_checkControl (pc n : ℕ) (s : K → List Γ) (t : Store K) :
    NatCounters.Eval (checkControl n) (encode pc s) t ↔ pc = n ∧ t = encode 0 s := by
  simp only [checkControl, eval_mul, eval_char, NatCounters.Step, encode_control,
    encode_update_control]
  constructor
  · rintro ⟨u, ⟨hn, rfl⟩, hz, rfl⟩
    simp only [encode_control] at hz
    exact ⟨by omega, by rw [hz]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, ⟨le_rfl, by rw [Nat.sub_self]⟩, rfl, rfl⟩

noncomputable def encodeCfg (support : Finset Λ) (c : Cfg K Γ Λ V) : Store K :=
  encode (controlId support c.l c.var) c.stk

/-- Execute one supported TM2 label and change the control counter to its successor. -/
noncomputable def machineStep (M : Λ → Stmt K Γ Λ V) (support : Finset Λ) : Instr K :=
  choose (fun (q, v) =>
    checkControl (controlId support (some q) v) * stmtProgram (controlId support) (M q) v)
    ((support ×ˢ (Finset.univ : Finset V)).toList)

theorem eval_machineStep (M : Λ → Stmt K Γ Λ V) (support : Finset Λ)
    (c : Cfg K Γ Λ V) (hc : c.l ∈ support.insertNone) (t : Store K) :
    NatCounters.Eval (machineStep M support) (encodeCfg support c) t ↔
      ∃ c' ∈ TM2.step M c, t = encodeCfg support c' := by
  rcases c with ⟨q, v, s⟩
  simp only [machineStep, eval_choose, Prod.exists, Finset.mem_toList, Finset.mem_product,
    Finset.mem_univ, and_true, eval_mul, encodeCfg]
  cases q with
  | none =>
    constructor
    · rintro ⟨r, w, hr, u, hu, ht⟩
      have he := (eval_checkControl _ _ _ _).mp hu
      exact False.elim ((controlId_pos hr w).ne' he.1.symm)
    · simp
  | some q =>
    have hq := Finset.some_mem_insertNone.mp hc
    constructor
    · rintro ⟨r, w, hr, u, hu, ht⟩
      obtain ⟨he, rfl⟩ := (eval_checkControl _ _ _ _).mp hu
      obtain ⟨rfl, rfl⟩ := (controlId_inj hq hr).mp he
      exact ⟨TM2.stepAux (M q) v s, rfl, (eval_stmtProgram _ _ _ _ _).mp ht⟩
    · rintro ⟨c', hstep, rfl⟩
      have he : c' = TM2.stepAux (M q) v s := (Option.some.inj (Option.mem_def.mp hstep)).symm
      subst c'
      exact ⟨q, v, hq, _, (eval_checkControl _ _ _ _).mpr ⟨rfl, rfl⟩,
        (eval_stmtProgram _ _ _ _ _).mpr rfl⟩

theorem eval_machineLoop [Inhabited Λ] (M : Λ → Stmt K Γ Λ V) (support : Finset Λ)
    (hM : TM2.Supports M support) (c : Cfg K Γ Λ V) (hc : c.l ∈ support.insertNone)
    (t : Store K) :
    NatCounters.Eval (machineStep M support).star (encodeCfg support c) t ↔
      ∃ c', TM2.Reaches M c c' ∧ t = encodeCfg support c' := by
  constructor
  · intro hp
    have loop : ∃ c', TM2.Reaches M c c' ∧ c'.l ∈ support.insertNone ∧ t = encodeCfg support c' := by
      change ReflTransGen (NatCounters.Eval (machineStep M support)) (encodeCfg support c) t at hp
      induction hp with
      | refl => exact ⟨c, .refl, hc, rfl⟩
      | tail _ h ih =>
        obtain ⟨d, hd, hd', rfl⟩ := ih
        obtain ⟨d', hdd', rfl⟩ := (eval_machineStep M support d hd' _).mp h
        exact ⟨d', hd.tail hdd', TM2.step_supports M hM hdd' hd', rfl⟩
    obtain ⟨d, hd, _, rfl⟩ := loop
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    have loop : d.l ∈ support.insertNone ∧
        NatCounters.Eval (machineStep M support).star (encodeCfg support c) (encodeCfg support d) := by
      induction hd with
      | refl => exact ⟨hc, ReflTransGen.refl⟩
      | @tail x y _ hxy ih =>
        exact ⟨TM2.step_supports M hM hxy ih.1,
          (eval_star _ _ _ _).mp ih.2 |>.tail
            ((eval_machineStep M support x ih.1 _).mpr ⟨y, hxy, rfl⟩)⟩
    exact loop.2

omit [DecidableEq K] in
theorem encodeCfg_control_eq_zero_iff (support : Finset Λ) (c : Cfg K Γ Λ V)
    (hc : c.l ∈ support.insertNone) :
    encodeCfg support c .control = 0 ↔ c.l = none := by
  rcases c with ⟨(_ | q), v, s⟩
  · simp [encodeCfg, controlId]
  · simp [encodeCfg, (controlId_pos (Finset.some_mem_insertNone.mp hc) v).ne']

end

end Stacks
end NilpotentRegister
