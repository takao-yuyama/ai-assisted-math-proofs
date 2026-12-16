import KanazawaSalvati.Grammar
import KanazawaSalvati.Regroup
import Lean.Elab.Tactic.Omega

/-! The terminal-contribution formula and neutrality of rule contributions. -/

namespace WellNestedWordProblem.MCFG

def numberedComponents (dims : List ℕ) : List WellNestedMCFG.Variable :=
  dims.zipIdx.flatMap (fun p => (List.range p.1).map (fun j => (p.2, j)))

theorem bodyVariables_numbered {N : Type*} (arity : N → ℕ) (body : List N) :
    WellNestedMCFG.bodyVariables arity body = numberedComponents (body.map arity) := by
  simp [WellNestedMCFG.bodyVariables, numberedComponents, List.zipIdx_map, List.flatMap_map]

theorem map_getD_range {α : Type*} (ws : List α) (fallback : α) :
    (List.range ws.length).map (fun j => ws.getD j fallback) = ws := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simpa only [List.getElem_map, List.getElem_range] using
    (List.getElem_eq_getD (l := ws) (i := j) (h := hj') fallback).symm

theorem eval_numberedComponents {α : Type*} (args : List (WellNestedMCFG.Tuple α)) :
    (numberedComponents (args.map List.length)).flatMap
      (fun v => (args.getD v.1 []).getD v.2 []) = args.flatten.flatten := by
  simp only [numberedComponents, List.zipIdx_map, List.flatMap_map,
    List.flatMap_assoc]
  change args.zipIdx.flatMap
    (fun p => (List.range p.1.length).flatMap (fun j => (args.getD p.2 []).getD j [])) = _
  have he : args.zipIdx.flatMap
      (fun p => (List.range p.1.length).flatMap (fun j => (args.getD p.2 []).getD j [])) =
      args.zipIdx.flatMap (fun p => p.1.flatten) := by
    apply List.flatMap_congr
    intro p hp
    have hh := List.mem_zipIdx' hp
    have ha : args.getD p.2 [] = p.1 := by
      rw [← List.getElem_eq_getD (h := hh.1)]
      exact hh.2.symm
    rw [ha]
    rw [List.flatMap_def, map_getD_range]
  rw [he, ← List.flatMap_map Prod.fst List.flatten, List.zipIdx_map_fst]
  rw [List.flatMap_def, List.flatten_flatten]

theorem eval_bodyVariables {α N : Type*} (arity : N → ℕ)
    {body : List N} {args : List (WellNestedMCFG.Tuple α)}
    (h : List.Forall₂ (fun A ws => ws.length = arity A) body args) :
    (WellNestedMCFG.bodyVariables arity body).flatMap
      (fun v => (args.getD v.1 []).getD v.2 []) = args.flatten.flatten := by
  have he : body.map arity = args.map List.length := by
    induction h with
    | nil => rfl
    | cons ha h ih => simp [ha, ih]
  rw [bodyVariables_numbered, he]
  exact eval_numberedComponents args

theorem value_evalTerms {α β : Type*} [AddCommMonoid β] (weight : α → β)
    (args : List (WellNestedMCFG.Tuple α)) (ts : List (WellNestedMCFG.Term α)) :
    value weight (WellNestedMCFG.evalTerms args ts).flatten = value weight (WellNestedMCFG.terminals ts) +
      value (fun v : WellNestedMCFG.Variable => value weight ((args.getD v.1 []).getD v.2 [])) (WellNestedMCFG.vars ts) := by
  unfold WellNestedMCFG.evalTerms
  rw [Regroup.flatten_map_flatMap]
  unfold WellNestedMCFG.terminals WellNestedMCFG.vars
  induction ts.flatten with
  | nil => simp
  | cons s ss ih =>
    cases s with
    | inl a => simp [WellNestedMCFG.evalSymbol, ih, add_assoc]
    | inr v => simp [WellNestedMCFG.evalSymbol, ih, add_left_comm]

theorem terminal_contribution_formula {α β N : Type*} [AddCommMonoid β]
    (weight : α → β) (arity : N → ℕ) (p : WellNestedMCFG.Rule α N) (args : List (WellNestedMCFG.Tuple α))
    (hn : (WellNestedMCFG.vars p.terms).Perm (WellNestedMCFG.bodyVariables arity p.body))
    (ha : List.Forall₂ (fun A ws => ws.length = arity A) p.body args) :
    value weight (WellNestedMCFG.evalTerms args p.terms).flatten =
      value weight (WellNestedMCFG.terminals p.terms) + value weight args.flatten.flatten := by
  rw [value_evalTerms, value_perm _ hn]
  have hv : value weight ((WellNestedMCFG.bodyVariables arity p.body).flatMap
      (fun v => (args.getD v.1 []).getD v.2 [])) =
      value (fun v : WellNestedMCFG.Variable => value weight ((args.getD v.1 []).getD v.2 []))
        (WellNestedMCFG.bodyVariables arity p.body) := by
    induction WellNestedMCFG.bodyVariables arity p.body with
    | nil => simp
    | cons v vs ih => simp only [List.flatMap_cons, value_append, value_cons, ih]
  rw [← hv, eval_bodyVariables arity ha]

theorem _root_.WellNestedMCFG.Grammar.neutral_contribution {α β N : Type*} [AddCommMonoid β]
    (weight : α → β) {G : WellNestedMCFG.Grammar α N} (hp : G.Productive)
    (hz : G.Neutral weight) (hwn : G.WellNested) {p : WellNestedMCFG.Rule α N} (hrule : p ∈ G.rules) :
    value weight (WellNestedMCFG.terminals p.terms) = 0 := by
  have hargs : ∀ body : List N, ∃ args, List.Forall₂ G.Derives body args := by
    intro body
    induction body with
    | nil => exact ⟨[], .nil⟩
    | cons A body ih =>
      obtain ⟨ws, hws⟩ := hp A
      obtain ⟨args, hargs⟩ := ih
      exact ⟨ws :: args, .cons hws hargs⟩
  obtain ⟨args, hargs⟩ := hargs p.body
  have ha := hargs.imp (fun A ws h => h.arity)
  have hzero : ∀ {body : List N} {args : List (WellNestedMCFG.Tuple α)},
      List.Forall₂ G.Derives body args → value weight args.flatten.flatten = 0 := by
    intro body args h
    induction h with
    | nil => simp
    | @cons A ws body args hd hargs ih =>
      simp only [List.flatten_cons, List.flatten_append, value_append]
      rw [hz A ws hd, ih, add_zero]
  have hall := hzero hargs
  have hhead := hz p.head _ (WellNestedMCFG.Grammar.Derives.step p hrule args hargs)
  rw [terminal_contribution_formula weight G.arity p args (hwn p hrule).1 ha,
    hall, add_zero] at hhead
  exact hhead

end WellNestedWordProblem.MCFG
