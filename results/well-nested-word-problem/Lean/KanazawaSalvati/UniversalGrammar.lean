import KanazawaSalvati.Grammar
import KanazawaSalvati.TupleClosure
import Mathlib.Data.Set.Finite.List

/-! The actual finite rule schemata of Gψ[r], separate from tuple derivations. -/

namespace WellNestedWordProblem.MCFG

def variableTuple {α : Type*} (r i : ℕ) : List (WellNestedMCFG.Term α) :=
  (List.range r).map (fun j => [Sum.inr (i, j)])

def terminalSides {α : Type*} (sides : Sides α) : Sides (WellNestedMCFG.Symbol α) :=
  sides.map (fun p => (p.1.map Sum.inl, p.2.map Sum.inl))

def universalArity (r : ℕ) (A : Fin 2) : ℕ := if A = 0 then r else 1

inductive UniversalRule {α : Type*} (M : WellNestedMCFG.Language α) (r : ℕ) :
    WellNestedMCFG.Rule α (Fin 2) → Prop
  | empty : UniversalRule M r ⟨0, [], List.replicate r []⟩
  | letter (sides : Sides α) (hs : sides.length = r) (hm : sideWord sides ∈ M) :
      UniversalRule M r ⟨0, [0], surround (terminalSides sides) (variableTuple r 0)⟩
  | regroup (ts : List (WellNestedMCFG.Term α)) (ht : ts.length = r)
      (hreg : Regroup (variableTuple r 0) ts) :
      UniversalRule M r ⟨0, [0], ts⟩
  | binary (i : ℕ) (hi : i ≤ r) (ts : List (WellNestedMCFG.Term α)) (ht : ts.length = r)
      (hreg : Regroup (insertTuple (variableTuple r 0) (variableTuple r 1) i) ts) :
      UniversalRule M r ⟨0, [0, 0], ts⟩
  | start : UniversalRule M r ⟨1, [0], [(variableTuple r 0).flatten]⟩

namespace UniversalRule

theorem finite {α : Type*} [Finite α] (M : WellNestedMCFG.Language α) (r : ℕ) :
    {p : WellNestedMCFG.Rule α (Fin 2) | UniversalRule M r p}.Finite := by
  let E : Set (WellNestedMCFG.Rule α (Fin 2)) := {⟨0, [], List.replicate r []⟩}
  let S : Set (WellNestedMCFG.Rule α (Fin 2)) := {⟨1, [0], [(variableTuple r 0).flatten]⟩}
  let L : Set (WellNestedMCFG.Rule α (Fin 2)) :=
    (fun sides => ⟨0, [0], surround (terminalSides sides) (variableTuple r 0)⟩) ''
      {sides : Sides α | sides.length = r}
  let U : Set (WellNestedMCFG.Rule α (Fin 2)) :=
    (fun ts => ⟨0, [0], ts⟩) ''
      {ts | ts.length = r ∧ Regroup (variableTuple r 0) ts}
  let B : Set (WellNestedMCFG.Rule α (Fin 2)) :=
    ⋃ i ∈ (Finset.range (r + 1) : Set ℕ),
      (fun ts => ⟨0, [0, 0], ts⟩) ''
        {ts | ts.length = r ∧
          Regroup (insertTuple (variableTuple r 0) (variableTuple r 1) i) ts}
  have hL : L.Finite := (List.finite_length_eq (Option α × Option α) r).image _
  have hU : U.Finite := (Regroup.finite (variableTuple r 0) r).image _
  have hB : B.Finite := (Finset.range (r + 1)).finite_toSet.biUnion
    (fun i _ => (Regroup.finite
      (insertTuple (variableTuple r 0) (variableTuple r 1) i) r).image _)
  have hc : (E ∪ L ∪ U ∪ B ∪ S).Finite :=
    ((((Set.finite_singleton _).union hL).union hU).union hB).union (Set.finite_singleton _)
  apply hc.subset
  intro p hp
  cases hp with
  | empty => exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  | letter sides hs hm => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨sides, hs, rfl⟩)))
  | regroup ts ht hreg => exact Or.inl (Or.inl (Or.inr ⟨ts, ⟨ht, hreg⟩, rfl⟩))
  | binary i hi ts ht hreg =>
    apply Or.inl ∘ Or.inr
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨by simpa using Nat.lt_succ_of_le hi, ⟨ts, ⟨ht, hreg⟩, rfl⟩⟩⟩
  | start => exact Or.inr rfl

end UniversalRule

@[simp] theorem vars_variableTuple {α : Type*} (r i : ℕ) :
    WellNestedMCFG.vars (variableTuple (α := α) r i) = (List.range r).map (fun j => (i, j)) := by
  simp [WellNestedMCFG.vars, variableTuple, ← List.flatMap_def, ← List.map_eq_flatMap]

theorem vars_surround {α : Type*} (sides : Sides α) (ts : List (WellNestedMCFG.Term α))
    (h : sides.length = ts.length) :
    WellNestedMCFG.vars (surround (terminalSides sides) ts) = WellNestedMCFG.vars ts := by
  induction sides generalizing ts with
  | nil =>
    have : ts = [] := List.length_eq_zero_iff.mp h.symm
    subst ts
    rfl
  | cons p sides ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      cases p with
      | mk a b =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        cases a <;> cases b <;>
          simpa [WellNestedMCFG.vars, surround, terminalSides] using ih ts h

@[simp] theorem bodyVariables_unary (r : ℕ) :
    WellNestedMCFG.bodyVariables (universalArity r) [0] = (List.range r).map (fun j => (0, j)) := by
  simp [WellNestedMCFG.bodyVariables, universalArity, List.zipIdx]

@[simp] theorem bodyVariables_binary (r : ℕ) :
    WellNestedMCFG.bodyVariables (universalArity r) [0, 0] =
      (List.range r).map (fun j => (0, j)) ++ (List.range r).map (fun j => (1, j)) := by
  simp [WellNestedMCFG.bodyVariables, universalArity, List.zipIdx]

theorem UniversalRule.valid {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ}
    {p : WellNestedMCFG.Rule α (Fin 2)} (h : UniversalRule M r p) : p.Valid (universalArity r) := by
  cases h with
  | empty => simp [WellNestedMCFG.Rule.Valid, WellNestedMCFG.vars, WellNestedMCFG.bodyVariables, universalArity]
  | letter sides hs hm =>
    constructor
    · have hh : (terminalSides sides).length = (variableTuple (α := α) r 0).length := by
        simpa [terminalSides, variableTuple] using hs
      simpa [variableTuple, universalArity] using (surround_length hh)
    · rw [vars_surround sides _ (by simpa [variableTuple] using hs)]
      rw [vars_variableTuple, bodyVariables_unary]
  | regroup ts ht hreg =>
    constructor
    · simpa [universalArity] using ht
    · change (WellNestedMCFG.vars ts).Subperm _
      have he : WellNestedMCFG.vars ts = WellNestedMCFG.vars (variableTuple r 0) := congrArg
        (List.filterMap (fun s : WellNestedMCFG.Symbol α => match s with
          | .inl _ => none | .inr v => some v)) hreg.flatten_eq
      rw [he, vars_variableTuple, bodyVariables_unary]
  | binary i hi ts ht hreg =>
    constructor
    · simpa [universalArity] using ht
    · have hp := (flatten_insertTuple_perm
        (variableTuple (α := α) r 0) (variableTuple r 1) i).filterMap
          (fun s => match s with | .inl _ => none | .inr v => some v)
      change (WellNestedMCFG.vars ts).Subperm _
      have he : WellNestedMCFG.vars ts = WellNestedMCFG.vars (insertTuple (variableTuple r 0) (variableTuple r 1) i) :=
        congrArg (List.filterMap (fun s : WellNestedMCFG.Symbol α => match s with
          | .inl _ => none | .inr v => some v)) hreg.flatten_eq
      rw [he]
      rw [List.filterMap_append] at hp
      change (WellNestedMCFG.vars (insertTuple (variableTuple (α := α) r 0) (variableTuple r 1) i)).Perm
        (WellNestedMCFG.vars (variableTuple (α := α) r 0) ++ WellNestedMCFG.vars (variableTuple (α := α) r 1)) at hp
      rw [vars_variableTuple, vars_variableTuple] at hp
      rw [bodyVariables_binary]
      exact hp.subperm
  | start =>
    constructor
    · simp [universalArity]
    · change (WellNestedMCFG.vars [(variableTuple (α := α) r 0).flatten]).Subperm _
      have he : WellNestedMCFG.vars [(variableTuple (α := α) r 0).flatten] =
          WellNestedMCFG.vars (variableTuple (α := α) r 0) := by
        simp only [WellNestedMCFG.vars, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [he, vars_variableTuple, bodyVariables_unary]

def universalGrammar {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) (r : ℕ) (hr : 0 < r) : WellNestedMCFG.Grammar α (Fin 2) where
  arity := universalArity r
  arity_pos := by intro A; simp only [universalArity]; split <;> omega
  start := 1
  start_arity := by simp [universalArity]
  rules := {p | UniversalRule (minimalNeutral weight) r p}
  rules_finite := UniversalRule.finite _ _
  valid := fun _ hp => hp.valid

end WellNestedWordProblem.MCFG
