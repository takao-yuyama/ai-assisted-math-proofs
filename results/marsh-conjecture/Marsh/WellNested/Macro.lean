import Marsh.WellNested.Grammar

/-! A macro call interposes its arguments between the components of a tuple.
The argument terms are evaluated in the caller's environment. -/

namespace Marsh.MCFG

open WellNestedMCFG

variable {α N : Type*}

/-- Insert the words of `gaps` between consecutive components. -/
def interpose : Tuple α → Tuple α → Word α
  | [], _ => []
  | u :: us, [] => u ++ us.flatten
  | u :: us, v :: vs => u ++ v ++ interpose us vs

inductive Expr (α N : Type*) where
  | empty
  | literal (a : α)
  | param (i : ℕ)
  | append (left right : Expr α N)
  | call (name : N) (arguments : List (Expr α N))

/-- Concatenation of a list of expressions, in reading order. -/
def Expr.join : List (Expr α N) → Expr α N
  | [] => .empty
  | e :: es => .append e (join es)

abbrev Parameters (α : Type*) := ℕ → Word α → Prop
abbrev Tuples (α N : Type*) := N → Tuple α → Prop

/-- Interpret calls using the given relation on nonterminals and tuples. -/
inductive Evaluates (param : Parameters α) (tuple : Tuples α N) : Expr α N → Word α → Prop
  | empty : Evaluates param tuple .empty []
  | literal (a : α) : Evaluates param tuple (.literal a) [a]
  | param {i w} : param i w → Evaluates param tuple (.param i) w
  | append {a b u v} : Evaluates param tuple a u → Evaluates param tuple b v →
      Evaluates param tuple (.append a b) (u ++ v)
  | call {A es ws us} : tuple A us → List.Forall₂ (Evaluates param tuple) es ws →
      us.length = es.length + 1 → Evaluates param tuple (.call A es) (interpose us ws)

variable {param : Parameters α} {tuple : Tuples α N}

@[simp] theorem evaluates_join_iff {es : List (Expr α N)} {w : Word α} :
    Evaluates param tuple (Expr.join es) w ↔
      ∃ ws, List.Forall₂ (Evaluates param tuple) es ws ∧ ws.flatten = w := by
  induction es generalizing w with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨[], .nil, rfl⟩
    · rintro ⟨ws, h, eq⟩
      cases h
      subst w
      exact .empty
  | cons e es ih =>
    constructor
    · intro h
      cases h with
      | append left right =>
        obtain ⟨vs, hvs, rfl⟩ := ih.mp right
        exact ⟨_ :: vs, .cons left hvs, rfl⟩
    · rintro ⟨ws, h, rfl⟩
      cases h with
      | cons he hes => exact .append he (ih.mpr ⟨_, hes, rfl⟩)

abbrev Token (α N : Type*) := Sum (Expr α N) Variable
abbrev Layout (α N : Type*) := List (Token α N)

def layoutVars (xs : Layout α N) : List Variable := xs.filterMap Sum.getRight?

def colors (xs : Layout α N) : List ℕ := (layoutVars xs).map Prod.fst

@[simp] theorem layoutVars_append (xs ys : Layout α N) :
    layoutVars (xs ++ ys) = layoutVars xs ++ layoutVars ys := by simp [layoutVars]

@[simp] theorem layoutVars_exprs (es : List (Expr α N)) :
    layoutVars (es.map Sum.inl) = [] := by induction es <;> simp_all [layoutVars]

@[simp] theorem colors_append (xs ys : Layout α N) :
    colors (xs ++ ys) = colors xs ++ colors ys := by simp [colors]

/-- A layout evaluation with fixed choices for the child tuples. -/
def TokenEvaluates (param : Parameters α) (tuple : Tuples α N) (arg : ℕ → Tuple α) :
    Token α N → Word α → Prop
  | .inl e, w => Evaluates param tuple e w
  | .inr (i, j), w => w = (arg i).getD j []

def LayoutEvaluates (param : Parameters α) (tuple : Tuples α N) (arg : ℕ → Tuple α)
    (xs : Layout α N) (w : Word α) : Prop :=
  ∃ ws, List.Forall₂ (TokenEvaluates param tuple arg) xs ws ∧ ws.flatten = w

variable {arg : ℕ → Tuple α}

@[simp] theorem layoutEvaluates_nil_iff {w : Word α} :
    LayoutEvaluates param tuple arg [] w ↔ w = [] := by
  simp [LayoutEvaluates]

theorem layoutEvaluates_cons_iff {x : Token α N} {xs : Layout α N} {w : Word α} :
    LayoutEvaluates param tuple arg (x :: xs) w ↔
      ∃ u v, TokenEvaluates param tuple arg x u ∧ LayoutEvaluates param tuple arg xs v ∧ w = u ++ v := by
  constructor
  · rintro ⟨ws, h, rfl⟩
    cases h with
    | cons hx hxs => exact ⟨_, _, hx, ⟨_, hxs, rfl⟩, rfl⟩
  · rintro ⟨u, v, hu, ⟨ws, hs, rfl⟩, rfl⟩
    exact ⟨u :: ws, .cons hu hs, rfl⟩

theorem layoutEvaluates_append_iff {xs ys : Layout α N} {w : Word α} :
    LayoutEvaluates param tuple arg (xs ++ ys) w ↔
      ∃ u v, LayoutEvaluates param tuple arg xs u ∧ LayoutEvaluates param tuple arg ys v ∧ w = u ++ v := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, layoutEvaluates_cons_iff]
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := ih.mp hv
      exact ⟨u ++ a, b, ⟨u, a, hu, ha, rfl⟩, hb, by simp [List.append_assoc]⟩
    · rintro ⟨u, v, ⟨a, b, ha, hb, rfl⟩, hv, rfl⟩
      exact ⟨a, b ++ v, ha, ih.mpr ⟨b, v, hb, hv, rfl⟩, by simp [List.append_assoc]⟩

theorem layoutEvaluates_exprs_iff {es : List (Expr α N)} {w : Word α} :
    LayoutEvaluates param tuple arg (es.map Sum.inl) w ↔ Evaluates param tuple (Expr.join es) w := by
  rw [evaluates_join_iff]
  simp only [LayoutEvaluates, List.forall₂_map_left_iff]
  rfl

/-- The chosen tuple of a child absent from the layout can be changed freely. -/
theorem LayoutEvaluates.congr {other : ℕ → Tuple α} {xs : Layout α N} {w : Word α}
    (h : LayoutEvaluates param tuple arg xs w)
    (agree : ∀ i ∈ colors xs, arg i = other i) : LayoutEvaluates param tuple other xs w := by
  obtain ⟨ws, hws, hw⟩ := h
  refine ⟨ws, List.forall₂_iff_get.mpr ⟨hws.length_eq, ?_⟩, hw⟩
  intro j hj hwsj
  have related := hws.get hj hwsj
  have hx := List.get_mem (l := xs) ⟨j, hj⟩
  cases htoken : xs.get ⟨j, hj⟩ with
  | inl e =>
    rw [htoken] at related
    exact related
  | inr v =>
    have mv : v.1 ∈ colors xs := by
      unfold colors layoutVars
      exact List.mem_map.mpr ⟨v, List.mem_filterMap.mpr ⟨xs.get ⟨j, hj⟩, hx,
        by rw [htoken]; rfl⟩, rfl⟩
    rw [htoken] at related
    change ws.get ⟨j, hwsj⟩ = (arg v.1).getD v.2 [] at related
    change ws.get ⟨j, hwsj⟩ = (other v.1).getD v.2 []
    rwa [← agree _ mv]

end Marsh.MCFG
