import KanazawaSalvati.NonterminalValues
import KanazawaSalvati.Serialization
import KanazawaSalvati.Higman
import Mathlib.Basic.Finite.Sigma

/-! The finite annotated nonterminal set in the neutralization construction. -/

namespace WellNestedWordProblem.MCFG

noncomputable def _root_.WellNestedMCFG.Grammar.nonterminalValue {α β N : Type*} [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) (A : N) : β :=
  Classical.choose (G.nonterminal_value weight hr hwn hker A)

theorem _root_.WellNestedMCFG.Grammar.nonterminalValue_spec {α β N : Type*} [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) {A : N} {ws : WellNestedMCFG.Tuple α} (h : G.Derives A ws) :
    value weight ws.flatten = G.nonterminalValue weight hr hwn hker A :=
  Classical.choose_spec (G.nonterminal_value weight hr hwn hker A) ws h

theorem _root_.WellNestedMCFG.Grammar.nonterminalValue_start {α β N : Type*} [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) :
    G.nonterminalValue weight hr hwn hker G.start = 0 := by
  obtain ⟨ws, hws⟩ := hr.1 G.start
  rw [← G.nonterminalValue_spec weight hr hwn hker hws]
  exact G.start_value weight hker hws

theorem _root_.WellNestedMCFG.Grammar.contribution_value {α β N : Type*} [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) {p : WellNestedMCFG.Rule α N} (hp : p ∈ G.rules) :
    G.nonterminalValue weight hr hwn hker p.head = value weight (WellNestedMCFG.terminals p.terms) +
      (p.body.map (G.nonterminalValue weight hr hwn hker)).sum := by
  obtain ⟨args, hargs⟩ := WellNestedMCFG.Grammar.Productive.forall₂_exists hr.1 p.body
  have ha := hargs.imp (fun _ _ h => h.arity)
  have hmap : ∀ {body : List N} {args : List (WellNestedMCFG.Tuple α)}, List.Forall₂ G.Derives body args →
      args.map (fun ws => value weight ws.flatten) =
        body.map (G.nonterminalValue weight hr hwn hker) := by
    intro body args h
    induction h with
    | nil => rfl
    | cons hd hargs ih =>
      simp only [List.map_cons, ih, G.nonterminalValue_spec weight hr hwn hker hd]
  have hhead := G.nonterminalValue_spec weight hr hwn hker (WellNestedMCFG.Grammar.Derives.step p hp args hargs)
  rw [← hhead, terminal_contribution_formula weight G.arity p args (hwn p hp).1 ha,
    value_flatten_twice, hmap hargs]

instance instFiniteSubtypeWordMemLanguageRepresentatives {α β : Type*} [Finite α] [AddCommMonoid β] (weight : α → β) (b : β) :
    Finite {u : WellNestedMCFG.Word α // u ∈ representatives weight b} := representatives_finite weight b

abbrev NeutralName {α β N : Type*} [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) :=
  Σ A : N, Σ u : {u : WellNestedMCFG.Word α // u ∈ representatives weight (G.nonterminalValue weight hr hwn hker A)},
    Layout u.val (G.arity A)

instance instFiniteNeutralName {α β N : Type*} [Finite α] [Finite N] [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) : Finite (NeutralName weight G hr hwn hker) := by
  unfold NeutralName
  infer_instance

theorem neutral_residue {α β N : Type*} [AddCommGroup β]
    (weight : α → β) (G : WellNestedMCFG.Grammar α N) (hr : G.Reduced) (hwn : G.WellNested)
    (hker : G.language ⊆ kernel weight) (name : NeutralName weight G hr hwn hker)
    {ws pieces : WellNestedMCFG.Tuple α} (hd : G.Derives name.1 ws)
    (hlen : pieces.length = name.2.2.markers.length + 1)
    (hinst : instantiate id name.2.2.markers pieces = ws) :
    value weight pieces.flatten = 0 := by
  have hh := value_instantiate weight id name.2.2.markers pieces hlen
  rw [hinst, name.2.2.letters] at hh
  have hv := G.nonterminalValue_spec weight hr hwn hker hd
  have hu : value weight name.2.1.val = G.nonterminalValue weight hr hwn hker name.1 := name.2.1.property.1
  change value weight ws.flatten = value weight pieces.flatten + value weight name.2.1.val at hh
  rw [hv, hu] at hh
  exact add_right_cancel (hh.symm.trans (zero_add _).symm)

end WellNestedWordProblem.MCFG
