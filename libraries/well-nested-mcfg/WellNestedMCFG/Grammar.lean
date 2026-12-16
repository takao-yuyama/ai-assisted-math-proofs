import WellNestedMCFG.Words
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Finite.Basic

/-!
Finite multiple context-free grammars in the Horn-clause presentation of
the Kanazawa–Salvati formulation. Variables `(i,j)` use zero-based body and component indices.
`WellNested` states non-deletion, increasing component order, and absence of
the forbidden alternating subsequence. No normal-form or simulation property
is included in the definition of a grammar.
-/

namespace WellNestedMCFG

abbrev Variable := ℕ × ℕ
abbrev Symbol (α : Type*) := Sum α Variable
abbrev Term (α : Type*) := List (Symbol α)

def vars {α : Type*} (ts : List (Term α)) : List Variable :=
  ts.flatten.filterMap (fun s => match s with | .inl _ => none | .inr v => some v)

def terminals {α : Type*} (ts : List (Term α)) : Word α :=
  ts.flatten.filterMap (fun s => match s with | .inl a => some a | .inr _ => none)

def evalSymbol {α : Type*} (args : List (Tuple α)) : Symbol α → Word α
  | .inl a => [a]
  | .inr (i, j) => (args.getD i []).getD j []

def evalTerms {α : Type*} (args : List (Tuple α)) (ts : List (Term α)) : Tuple α :=
  ts.map (List.flatMap (evalSymbol args))

structure Rule (α N : Type*) where
  head : N
  body : List N
  terms : List (Term α)

def bodyVariables {N : Type*} (arity : N → ℕ) (body : List N) : List Variable :=
  body.zipIdx.flatMap (fun p => (List.range (arity p.1)).map (fun j => (p.2, j)))

def Rule.Valid {α N : Type*} (arity : N → ℕ) (p : Rule α N) : Prop :=
  p.terms.length = arity p.head ∧
  (vars p.terms).Subperm (bodyVariables arity p.body)

def Rule.WellNested {α N : Type*} (arity : N → ℕ) (p : Rule α N) : Prop :=
  (vars p.terms).Perm (bodyVariables arity p.body) ∧
  (∀ i (hi : i < p.body.length),
    ((vars p.terms).filter (fun v => v.1 == i)).map Prod.snd =
      List.range (arity (p.body[i]'hi))) ∧
  (∀ i i' j k j' k', i ≠ i' → j < k → j' < k' →
    ¬ [(i, j), (i', j'), (i, k), (i', k')].Sublist (vars p.terms))

structure Grammar (α N : Type*) where
  arity : N → ℕ
  arity_pos : ∀ A, 0 < arity A
  start : N
  start_arity : arity start = 1
  rules : Set (Rule α N)
  rules_finite : rules.Finite
  valid : ∀ p ∈ rules, p.Valid arity

namespace Grammar

variable {α N : Type*}

def WellNested (G : Grammar α N) : Prop := ∀ p ∈ G.rules, p.WellNested G.arity

def Binary (G : Grammar α N) : Prop := ∀ p ∈ G.rules, p.body.length ≤ 2

inductive Derives (G : Grammar α N) : N → Tuple α → Prop
  | step (p : Rule α N) (hp : p ∈ G.rules) (args : List (Tuple α))
      (hargs : List.Forall₂ (Derives G) p.body args) :
      Derives G p.head (evalTerms args p.terms)

def language (G : Grammar α N) : Language α := {w | G.Derives G.start [w]}

theorem Derives.arity {G : Grammar α N} {A : N} {ws : Tuple α}
    (h : G.Derives A ws) : ws.length = G.arity A := by
  cases h with
  | step p hp args hargs =>
    simpa [evalTerms] using (G.valid p hp).1

def Productive (G : Grammar α N) : Prop := ∀ A, ∃ ws, G.Derives A ws

end Grammar

/-- Languages of finite well-nested MCFGs. Finite nonterminal sets are enumerated. -/
def IsWellNestedMCFL {α : Type*} (L : Language α) : Prop :=
  ∃ n, ∃ G : Grammar α (Fin (n + 1)), G.WellNested ∧ G.language = L

end WellNestedMCFG
