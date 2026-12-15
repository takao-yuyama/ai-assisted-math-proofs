import Marsh.ReturnReplay
import Mathlib

/-! Finite Aho indexed grammars with mixed, arbitrary right-hand sides.
A sentential form assigns its own stack to each nonterminal. A single step
may contract any one nonterminal occurrence, and an ordinary or pop rule
copies the residual stack to every nonterminal in its right-hand side.
The compiled binary grammar preserves derivations from every stack. -/

namespace Marsh.AhoNormalization

open ReturnReplay

universe u v z
variable {N : Type u} {F : Type v} {T : Type z}

abbrev Text (T : Type z) (N : Type u) := List (Sum T N)
abbrev Form (T : Type z) (N : Type u) (F : Type v) := List (Sum T (N × List F))

inductive Production (N : Type u) (F : Type v) (T : Type z)
  | ordinary (a : N) (rhs : Text T N)
  | push (a b : N) (f : F)
  | pop (a : N) (f : F) (rhs : Text T N)

abbrev AhoGrammar (N : Type u) (F : Type v) (T : Type z) := List (Production N F T)

def attach (σ : List F) : Sum T N → Sum T (N × List F)
  | .inl t => .inl t
  | .inr a => .inr (a,σ)

def instantiate (σ : List F) (p : Text T N) : Form T N F := p.map (attach σ)

inductive Expand (G : AhoGrammar N F T) : N → List F → Form T N F → Prop
  | ordinary {a p σ} : .ordinary a p ∈ G → Expand G a σ (instantiate σ p)
  | push {a b f σ} : .push a b f ∈ G → Expand G a σ [.inr (b,f::σ)]
  | pop {a f p σ} : .pop a f p ∈ G → Expand G a (f::σ) (instantiate σ p)

inductive Step (G : AhoGrammar N F T) : Form T N F → Form T N F → Prop
  | at_occurrence {a σ p} (l r : Form T N F) : Expand G a σ p →
      Step G (l ++ .inr (a,σ)::r) (l ++ p ++ r)

abbrev Steps (G : AhoGrammar N F T) := Relation.ReflTransGen (Step G)

def Generates (G : AhoGrammar N F T) (a : N) (σ : List F) (w : List T) : Prop :=
  Steps G [.inr (a,σ)] (w.map Sum.inl)

theorem expand_once {G : AhoGrammar N F T} {a σ p} (e : Expand G a σ p) :
    Steps G [.inr (a,σ)] p := Relation.ReflTransGen.single (by
  simpa using Step.at_occurrence [] [] e)

theorem step_context {G : AhoGrammar N F T} {u w} (h : Step G u w) (l r : Form T N F) :
    Step G (l++u++r) (l++w++r) := by
  cases h with
  | at_occurrence xs ys h =>
    simpa only [List.append_assoc,List.cons_append] using Step.at_occurrence (l++xs) (ys++r) h

theorem steps_context {G : AhoGrammar N F T} {u w} (h : Steps G u w) (l r : Form T N F) :
    Steps G (l++u++r) (l++w++r) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (step_context e l r)

theorem steps_append {G : AhoGrammar N F T} {u v x y} (a : Steps G u x) (b : Steps G v y) :
    Steps G (u++v) (x++y) := by
  apply Relation.ReflTransGen.trans (b := x++v)
  · simpa using steps_context a [] v
  · simpa using steps_context b x []

def width : Production N F T → ℕ
  | .ordinary _ p => p.length
  | .push _ _ _ => 0
  | .pop _ _ p => p.length

def maxWidth : AhoGrammar N F T → ℕ
  | [] => 0
  | h::t => max (width h) (maxWidth t)

theorem width_le {G : AhoGrammar N F T} {p} (hp : p ∈ G) : width p ≤ maxWidth G := by
  induction G with
  | nil => cases hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

/-- The auxiliary states consist of literal leaves and bounded right-hand-side tails. -/
abbrev State (G : AhoGrammar N F T) := N ⊕ (T ⊕ Short (Sum T N) (maxWidth G))

def original (G : AhoGrammar N F T) (a : N) : State G := .inl a
def literal (G : AhoGrammar N F T) (t : T) : State G := .inr (.inl t)
def suffix (G : AhoGrammar N F T) (p : Short (Sum T N) (maxWidth G)) : State G := .inr (.inr p)

def atom (G : AhoGrammar N F T) : Sum T N → State G
  | .inl t => literal G t
  | .inr a => original G a

inductive Normal (G : AhoGrammar N F T) : Grammar (State G) F T
  | ordinary {a p} (h : .ordinary a p ∈ G) :
      Normal G (.pass (original G a) (suffix G (shortCode (w := p) (width_le (p := .ordinary a p) h))))
  | push {a b f} (h : .push a b f ∈ G) : Normal G (.push (original G a) (original G b) f)
  | pop {a f p} (h : .pop a f p ∈ G) : Normal G (.pop (original G a) f (suffix G (shortCode (w := p) (width_le (p := .pop a f p) h))))
  | leaf (t : T) : Normal G (.finish (literal G t) [t])
  | empty {u} (h : shortWord u = []) : Normal G (.finish (suffix G u) [])
  | branch {u v x} (h : shortWord u = x::shortWord v) :
      Normal G (.branch (suffix G u) (atom G x) (suffix G v))

theorem terminal_bound {G : AhoGrammar N F T} {a w} (h : Normal G (.finish a w)) :
    w.length ≤ 1 := by cases h <;> simp

/-- Decode a normalized state as a source sentential form before expanding it. -/
def decode (G : AhoGrammar N F T) (σ : List F) : State G → Form T N F
  | .inl a => [.inr (a,σ)]
  | .inr (.inl t) => [.inl t]
  | .inr (.inr p) => instantiate σ (shortWord p)

theorem decode_atom (G : AhoGrammar N F T) (σ : List F) (x : Sum T N) :
    decode G σ (atom G x) = [attach σ x] := by cases x <;> rfl

theorem normal_sound {G : AhoGrammar N F T} {a σ w} (h : Derives (Normal G) a σ w) :
    Steps G (decode G σ a) (w.map Sum.inl) := by
  induction h with
  | finish hr =>
    cases hr with
    | leaf => exact .refl
    | empty h => simpa [decode,suffix,h,instantiate] using
        (Relation.ReflTransGen.refl (r := Step _) (a := []))
  | @pass a b σ w hr _ ih =>
    cases hr with
    | @ordinary a p hr =>
      have hc := decode_short (w := p) (width_le (p := .ordinary a p) hr)
      exact (expand_once (.ordinary hr)).trans (by simpa only [decode,suffix,hc] using ih)
  | @branch a b c σ x y hr _ _ ihx ihy =>
    cases hr with
    | branch h =>
      rw [List.map_append]
      dsimp [decode,suffix]
      rw [h]
      rw [decode_atom] at ihx
      simpa [instantiate,decode,suffix] using steps_append ihx ihy
  | push hr _ ih =>
    cases hr with
    | push hr => exact (expand_once (.push hr)).trans ih
  | pop hr _ ih =>
    cases hr with
    | @pop a f p hr =>
      have hc := decode_short (w := p) (width_le (p := .pop a _ p) hr)
      exact (expand_once (.pop hr)).trans (by simpa only [decode,suffix,hc] using ih)

/-- Read a sentential form using independent successful normalized
continuations at each decorated nonterminal. -/
inductive Reads (G : AhoGrammar N F T) : Form T N F → List T → Prop
  | nil : Reads G [] []
  | term {p w} (t : T) : Reads G p w → Reads G (.inl t::p) (t::w)
  | node {a σ p x y} : Derives (Normal G) (original G a) σ x → Reads G p y →
      Reads G (.inr (a,σ)::p) (x++y)

theorem Reads.append {G : AhoGrammar N F T} {p s u v} (hp : Reads G p u) (hs : Reads G s v) :
    Reads G (p++s) (u++v) := by
  induction hp with
  | nil => simpa using hs
  | term t _ ih => exact .term t ih
  | node d _ ih => simpa only [List.cons_append,List.append_assoc] using Reads.node d ih

theorem Reads.split {G : AhoGrammar N F T} (p s : Form T N F) {w} (h : Reads G (p++s) w) :
    ∃ u v, w = u++v ∧ Reads G p u ∧ Reads G s v := by
  induction p generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,h⟩
  | cons x p ih =>
    cases x with
    | inl t =>
      cases h with
      | term _ h =>
        obtain ⟨u,v,rfl,hu,hv⟩ := ih h
        exact ⟨t::u,v,rfl,.term t hu,hv⟩
    | inr pair =>
      obtain ⟨a,σ⟩ := pair
      cases h with
      | node d h =>
        obtain ⟨u,v,rfl,hu,hv⟩ := ih h
        exact ⟨_++u,v,(List.append_assoc ..).symm,.node d hu,hv⟩

theorem parse_rhs {G : AhoGrammar N F T} {σ : List F} (p : Text T N) {w : List T}
    (bound : p.length ≤ maxWidth G) (h : Reads G (instantiate σ p) w) :
    Derives (Normal G) (suffix G (shortCode bound)) σ w := by
  induction p generalizing w with
  | nil => cases h; exact .finish (.empty (decode_short bound))
  | cons x p ih =>
    have cap : p.length ≤ maxWidth G := by simpa using (Nat.le_succ p.length).trans bound
    have hb : Normal G (.branch (suffix G (shortCode bound)) (atom G x) (suffix G (shortCode cap))) :=
      .branch (by simp only [decode_short])
    cases x with
    | inl t =>
      cases h with
      | term _ tail => exact .branch hb (.finish (.leaf t)) (ih cap tail)
    | inr a =>
      cases h with
      | node d tail => exact .branch hb d (ih cap tail)

theorem contract {G : AhoGrammar N F T} {a σ p w} (e : Expand G a σ p) (h : Reads G p w) :
    Derives (Normal G) (original G a) σ w := by
  cases e with
  | ordinary hr => exact .pass (.ordinary hr) (parse_rhs _ (width_le hr) h)
  | push hr =>
    cases h with
    | node d tail => cases tail; simpa using Derives.push (.push hr) d
  | pop hr => exact .pop (.pop hr) (parse_rhs _ (width_le hr) h)

theorem step_back {G : AhoGrammar N F T} {p s w} (step : Step G p s) (h : Reads G s w) :
    Reads G p w := by
  cases step with
  | @at_occurrence a σ p l r e =>
    rw [List.append_assoc] at h
    obtain ⟨left,rest,rfl,hl,hr⟩ := h.split l (p++r)
    obtain ⟨inside,right,rfl,hi,hR⟩ := hr.split p r
    exact hl.append (.node (contract e hi) hR)

theorem steps_back {G : AhoGrammar N F T} {p s w} (h : Steps G p s) (read : Reads G s w) :
    Reads G p w := by
  induction h with
  | refl => exact read
  | tail _ e ih => exact ih (step_back e read)

theorem reads_terminals (G : AhoGrammar N F T) (w : List T) : Reads G (w.map Sum.inl) w := by
  induction w with
  | nil => exact .nil
  | cons t ts ih => exact .term t ih

/-- Equality of the conventional arbitrary-position output language and
the compiled binary derivation relation, valid for every start and stack. -/
theorem language_iff (G : AhoGrammar N F T) (a : N) (σ : List F) (w : List T) :
    Generates G a σ w ↔ Derives (Normal G) (original G a) σ w := by
  constructor
  · intro gen
    have r := steps_back gen (reads_terminals G w)
    cases r with
    | node d tail => cases tail; simpa using d
  · exact normal_sound


abbrev RuleCode (X : Type*) (F : Type*) (T : Type*) :=
  (X × Option T) ⊕ ((X × X) ⊕ ((X × X × X) ⊕ ((X × X × F) ⊕ (X × F × X))))

def decodeRule {X : Type*} : RuleCode X F T → Rule X F T
  | .inl (a,none) => .finish a []
  | .inl (a,some t) => .finish a [t]
  | .inr (.inl (a,b)) => .pass a b
  | .inr (.inr (.inl (a,b,c))) => .branch a b c
  | .inr (.inr (.inr (.inl (a,b,f)))) => .push a b f
  | .inr (.inr (.inr (.inr (a,f,b)))) => .pop a f b

/-- On finite alphabets the five binary rule shapes with at most one
terminal in each finish form a finite set, independently of the predicate
selecting the allowed rules. -/
theorem bounded_rules_finite {X : Type*} [Finite X] [Finite F] [Finite T] (G : Grammar X F T)
    (bound : ∀ a w, G (.finish a w) → w.length ≤ 1) : {p | G p}.Finite := by
  classical
  apply (Set.finite_range (decodeRule (X := X) (F := F) (T := T))).subset
  intro p hp
  cases p with
  | finish a w =>
    have cap := bound a w hp
    cases w with
    | nil => exact ⟨.inl (a,none),rfl⟩
    | cons t w =>
      cases w with
      | nil => exact ⟨.inl (a,some t),rfl⟩
      | cons t' w => simp at cap
  | pass a b => exact ⟨.inr (.inl (a,b)),rfl⟩
  | push a b f => exact ⟨.inr (.inr (.inr (.inl (a,b,f)))),rfl⟩
  | pop a f b => exact ⟨.inr (.inr (.inr (.inr (a,f,b)))),rfl⟩
  | branch a b c => exact ⟨.inr (.inr (.inl (a,b,c))),rfl⟩

theorem normal_finite [Finite N] [Finite F] [Finite T] (G : AhoGrammar N F T) :
    {p | Normal G p}.Finite :=
  bounded_rules_finite _ (fun _ _ => terminal_bound)

theorem list_of_finite_productions {P : Set (Production N F T)} (h : P.Finite) :
    ∃ G : AhoGrammar N F T, ∀ p, p ∈ G ↔ p ∈ P := by
  classical
  exact ⟨h.toFinset.toList,by simp⟩

#print axioms language_iff
#print axioms normal_finite

end Marsh.AhoNormalization
