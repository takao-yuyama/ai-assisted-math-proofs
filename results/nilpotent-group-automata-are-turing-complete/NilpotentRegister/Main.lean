import NilpotentRegister.EffectiveRuns
import NilpotentRegister.PrimeEncoding
import NilpotentRegister.Universal

namespace NilpotentRegister

open Program
open RegularExpression (char)

def initializeCounters : Code (Option Alphabet × TwoCounters.Op) :=
  char (none, TwoCounters.Op.add 1 0)

def finalize : Code (Option Alphabet × TwoCounters.Op) :=
  char (none, TwoCounters.Op.add (-1) 0)

private theorem eval_initialize (w : List Alphabet) (t : List Alphabet × TwoCounters.Store) :
    Eval (Labeled TwoCounters.Step) initializeCounters (w, (0, 0)) t ↔ t = (w, (1, 0)) := by
  rcases t with ⟨v, s⟩
  simp [initializeCounters, Labeled, TwoCounters.Step, Prod.ext_iff]

private theorem eval_finalize (s : List Alphabet × TwoCounters.Store) :
    Eval (Labeled TwoCounters.Step) finalize s (([] : List Alphabet), (0, 0)) ↔
      s = ([], (1, 0)) := by
  rcases s with ⟨w, x, y⟩
  simp [finalize, Labeled, TwoCounters.Step, Prod.ext_iff, eq_comm (a := ([] : List Alphabet))]
  omega

theorem eval_two_counters {K Alphabet : Type} [Fintype K] [DecidableEq K]
    (p : Code (Option Alphabet × NatCounters.Op K)) (w : List Alphabet) :
    Eval (Labeled TwoCounters.Step) (initializeCounters * PrimeEncoding.compile p * finalize)
      (w, (0, 0)) ([], (0, 0)) ↔
      Eval (Labeled NatCounters.Step) p (w, fun _ => 0) ([], fun _ => 0) := by
  have h₀ : PrimeEncoding.encodeStore (fun _ : K => 0) = (1, 0) := by
    simp [PrimeEncoding.encodeStore]
  constructor
  · rintro ⟨v, ⟨u, hu, hv⟩, hf⟩
    obtain rfl := (eval_initialize _ _).mp hu
    obtain rfl := (eval_finalize _).mp hf
    have hv' : Eval (Labeled TwoCounters.Step) (PrimeEncoding.compile p)
        (w, PrimeEncoding.encodeStore (fun _ : K => 0)) ([], (1, 0)) := by
      rwa [h₀]
    obtain ⟨⟨z, s⟩, hz, he⟩ :=
      (PrimeEncoding.eval_compile p (w, fun _ => 0) ([], (1, 0))).mp hv'
    have hw : z = [] := congrArg Prod.fst he
    have hs : s = fun _ => 0 :=
      PrimeEncoding.encodeStore_injective ((congrArg Prod.snd he).trans h₀.symm)
    simpa only [hw, hs] using hz
  · intro h
    refine ⟨([], (1, 0)), ⟨(w, (1, 0)), (eval_initialize _ _).mpr rfl, ?_⟩,
      (eval_finalize _).mpr rfl⟩
    have he := (PrimeEncoding.eval_compile p (w, fun _ => 0) ([], (1, 0))).mpr
      ⟨([], fun _ => 0), h, Prod.ext rfl h₀⟩
    simpa only [h₀] using he

/-- Blind group automata over the fixed group E × E recognize exactly the recursively
enumerable languages over a finite alphabet. This version uses the given primitive recursive
encoding of the alphabet. -/
theorem E.exists_blindGroupAutomaton_iff_rePred {Alphabet : Type} [Fintype Alphabet]
    [Primcodable Alphabet] (L : Language Alphabet) :
    (∃ m : BlindGroupAutomaton Alphabet (E × E), m.accepts = L) ↔ REPred fun w => w ∈ L := by
  constructor
  · rintro ⟨m, rfl⟩
    exact m.rePred_mem_accepts
  · intro hL
    obtain ⟨K, hk, hd, p, hp⟩ := Universal.exists_counter_program hL
    let _ : Fintype K := hk
    let _ : DecidableEq K := hd
    let q := initializeCounters * PrimeEncoding.compile p * finalize
    let r := BlindSimulation.compile q
    refine ⟨toFiniteControl (none, 1) r, ?_⟩
    ext w
    change (toFiniteControl (none, 1) r).Runs BlindSimulation.Action (w, 1) ([], 1) ↔ w ∈ L
    have hnop (s t : List Alphabet × (E × E)) :
        BlindSimulation.Action (none, 1) s t ↔ s = t := by
      rcases s with ⟨v, a⟩
      rcases t with ⟨w, b⟩
      simp [BlindSimulation.Action, BlindSimulation.RightMul, Labeled, Prod.ext_iff, eq_comm]
    rw [runs_toFiniteControl _ _ hnop]
    exact (BlindSimulation.eval_compile q w).trans ((eval_two_counters p w).trans (hp w))

/-- Recursive enumerability for any finite alphabet, numbered by a bijection with a finite
initial segment of the natural numbers. -/
def _root_.Language.IsRecursivelyEnumerable {Alphabet : Type} [Finite Alphabet]
    (L : Language Alphabet) : Prop :=
  letI : Fintype Alphabet := Fintype.ofFinite Alphabet
  letI : Primcodable Alphabet :=
    Primcodable.ofEquiv (Fin (Fintype.card Alphabet)) (Fintype.equivFin Alphabet)
  REPred fun w => w ∈ L

/-- Blind group automata over E × E recognize exactly the recursively enumerable
languages over every finite alphabet. -/
theorem E.exists_blindGroupAutomaton_iff_isRecursivelyEnumerable {Alphabet : Type} [Finite Alphabet]
    (L : Language Alphabet) :
    (∃ m : BlindGroupAutomaton Alphabet (E × E), m.accepts = L) ↔ L.IsRecursivelyEnumerable := by
  let _ : Fintype Alphabet := Fintype.ofFinite Alphabet
  let _ : Primcodable Alphabet :=
    Primcodable.ofEquiv (Fin (Fintype.card Alphabet)) (Fintype.equivFin Alphabet)
  exact E.exists_blindGroupAutomaton_iff_rePred L

end NilpotentRegister
