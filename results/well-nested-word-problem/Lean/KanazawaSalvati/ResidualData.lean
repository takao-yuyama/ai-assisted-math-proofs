import KanazawaSalvati.NeutralNames
import KanazawaSalvati.TemplateSemantics
import KanazawaSalvati.TermSimulation

namespace WellNestedWordProblem.MCFG

theorem finite_nat_bound {X : Type*} [Finite X] (f : X → ℕ) :
    ∃ r, 0 < r ∧ ∀ x, f x ≤ r := by
  obtain ⟨r, hr⟩ := (Set.finite_range f).bddAbove
  exact ⟨r + 1, by omega, fun x => by have hh := hr (Set.mem_range_self x); omega⟩

section

variable {α β N : Type*} [Finite α] [Finite N] [AddCommGroup β]
variable (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
  (hker : G.language ⊆ kernel weight)

local notation "Name" => NeutralName weight G hr hwn hker

def nameLayouts (names : List Name) : List (List (Option α)) :=
  names.map (fun name => name.2.2.markers)

abbrev RuleConfiguration :=
  Σ p : {p : WellNestedMCFG.Rule α N // p ∈ G.rules}, {names : List Name // names.length = p.val.body.length}

instance instFiniteRuleConfiguration : Finite (RuleConfiguration weight G hr hwn hker) := by
  let : Finite {p : WellNestedMCFG.Rule α N // p ∈ G.rules} := G.rules_finite
  let : ∀ p : {p : WellNestedMCFG.Rule α N // p ∈ G.rules},
      Finite {names : List Name // names.length = p.val.body.length} := fun p =>
    List.finite_length_eq Name p.val.body.length
  infer_instance

def configurationTerms (c : RuleConfiguration weight G hr hwn hker) : List (WellNestedMCFG.Term α) :=
  replaceTerms (bodyReplacement (nameLayouts weight G hr hwn hker c.2.val)) c.1.val.terms

theorem residual_bound : ∃ r, 0 < r ∧
    ∀ c : RuleConfiguration weight G hr hwn hker,
      (WellNestedMCFG.vars (configurationTerms weight G hr hwn hker c)).length ≤ r ∧
      (configurationTerms weight G hr hwn hker c).length +
        (WellNestedMCFG.terminals (configurationTerms weight G hr hwn hker c)).length ≤ r := by
  obtain ⟨r, hp, hb⟩ := finite_nat_bound (fun c : RuleConfiguration weight G hr hwn hker =>
    max (WellNestedMCFG.vars (configurationTerms weight G hr hwn hker c)).length
      ((configurationTerms weight G hr hwn hker c).length +
        (WellNestedMCFG.terminals (configurationTerms weight G hr hwn hker c)).length))
  exact ⟨r, hp, fun c => ⟨(Nat.le_max_left _ _).trans (hb c),
    (Nat.le_max_right _ _).trans (hb c)⟩⟩

def ResidualJudgment (r : ℕ) (A : N) (ws : WellNestedMCFG.Tuple α) : Prop :=
  ∃ name : Name, name.1 = A ∧ ∃ pieces : WellNestedMCFG.Tuple α,
    pieces.length = name.2.2.markers.length + 1 ∧
    instantiate id name.2.2.markers pieces = ws ∧
    UniversalTuples (minimalNeutral weight) r (pad r pieces)

def ResidualChild (r : ℕ) (state : Name × WellNestedMCFG.Tuple α) (ws : WellNestedMCFG.Tuple α) : Prop :=
  state.2.length = state.1.2.2.markers.length + 1 ∧
    instantiate id state.1.2.2.markers state.2 = ws ∧
    UniversalTuples (minimalNeutral weight) r (pad r state.2)

omit [Finite α] [Finite N] in
theorem choose_residual_children {r : ℕ} {body : List N} {args : List (WellNestedMCFG.Tuple α)}
    (h : List.Forall₂ (ResidualJudgment weight G hr hwn hker r) body args) :
    ∃ states : List (Name × WellNestedMCFG.Tuple α),
      states.map (fun state => state.1.1) = body ∧
      List.Forall₂ (ResidualChild weight G hr hwn hker r) states args := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons A ws body args hA hrest ih =>
    obtain ⟨name, hn, pieces, hlen, he, hu⟩ := hA
    obtain ⟨states, ht, hs⟩ := ih
    exact ⟨(name, pieces) :: states, by simp [hn, ht], .cons ⟨hlen, he, hu⟩ hs⟩

end

end WellNestedWordProblem.MCFG
