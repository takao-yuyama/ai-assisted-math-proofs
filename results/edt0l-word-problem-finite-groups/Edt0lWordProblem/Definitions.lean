import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Computability.Language

/-!
# EDT0L systems and word problems
-/

namespace Edt0lWordProblem

universe u v

/-- An EDT0L system with terminal alphabet X. The two summands of X ⊕ Nonterminal
distinguish terminals from nonterminals. A finite type indexes the available tables. -/
structure System (X : Type u) where
  Nonterminal : Type u
  Table : Type u
  finiteNonterminal : Finite Nonterminal
  finiteTable : Finite Table
  start : Nonterminal
  table : Table → FreeMonoid (X ⊕ Nonterminal) →* FreeMonoid (X ⊕ Nonterminal)
  fix_terminal : ∀ t a, table t (FreeMonoid.of (.inl a)) = FreeMonoid.of (.inl a)

namespace System

variable {X : Type u}

/-- Apply the tables in the given order, starting at the one-letter start word. -/
def derive (s : System X) (ts : List s.Table) : FreeMonoid (X ⊕ s.Nonterminal) :=
  ts.foldl (fun w t => s.table t w) (FreeMonoid.of (.inr s.start))

@[simp] theorem derive_nil (s : System X) :
    s.derive [] = FreeMonoid.of (.inr s.start) := rfl

theorem derive_append_singleton (s : System X) (ts : List s.Table) (t : s.Table) :
    s.derive (ts ++ [t]) = s.table t (s.derive ts) := by
  simp [derive, List.foldl_append]

/-- The words derived by the system that consist entirely of terminals. -/
def language (s : System X) : Language X :=
  {w | ∃ ts, s.derive ts = FreeMonoid.map Sum.inl (FreeMonoid.ofList w)}

@[simp] theorem mem_language (s : System X) (w : List X) :
    w ∈ s.language ↔ ∃ ts, s.derive ts = FreeMonoid.map Sum.inl (FreeMonoid.ofList w) := Iff.rfl

theorem table_map_inl (s : System X) (t : s.Table) (w : FreeMonoid X) :
    s.table t (FreeMonoid.map Sum.inl w) = FreeMonoid.map Sum.inl w := by
  have h : (s.table t).comp (FreeMonoid.map Sum.inl) = FreeMonoid.map Sum.inl :=
    FreeMonoid.hom_eq fun a => s.fix_terminal t a
  exact DFunLike.congr_fun h w

end System

/-- A language is EDT0L if it is the terminal language of an EDT0L system. -/
def IsEDT0L {X : Type u} (L : Language X) : Prop :=
  ∃ s : System X, s.language = L

/-- The words evaluated by the generating map to the group identity. -/
def wordProblem {X : Type u} {G : Type v} [Monoid G] (ev : FreeMonoid X →* G) : Language X :=
  {w | ev (FreeMonoid.ofList w) = 1}

@[simp] theorem mem_wordProblem {X : Type u} {G : Type v} [Monoid G] (ev : FreeMonoid X →* G)
    (w : List X) : w ∈ wordProblem ev ↔ ev (FreeMonoid.ofList w) = 1 := Iff.rfl

/-- There is a surjective evaluation on a finite alphabet with EDT0L word problem. -/
def HasEDT0LWordProblem (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : Finite X) (ev : FreeMonoid X →* G),
    Function.Surjective ev ∧ IsEDT0L (wordProblem ev)

end Edt0lWordProblem
