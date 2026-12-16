import WNQuotientRegionInterfaces

/-! For an arbitrary nondeleting production the marks owned by the merged
region are exactly the marks of that rule and of its open child regions. -/
namespace WellNestedWordProblem.Quotient.RegionWeights
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.GrammarFragments
variable {N T : Type} {G : Grammar T N}

def weight (f : T→Nat) (p : Piece G) := MCFG.value f (terminals p.terms)

theorem erased (f : T→Nat) (ts : List (Term T)) :
    MCFG.value f (evalTerms [] ts).flatten=MCFG.value f (terminals ts) := by
  rw [MCFG.value_evalTerms]
  simp [List.getD,MCFG.value]

theorem entries_erased (ps : List (Piece G)) (o : Nat) :
    (entries o ps).map (evalTerms [])=ps.map (fun p => evalTerms [] p.terms) := by
  induction ps generalizing o with
  | nil => rfl
  | cons p ps ih => simp [entries,eval_widen,ih]

theorem owned (f : T→Nat) (p : Rule T N) (member : p∈G.rules) (ps : List (Piece G))
    (names : ps.map Piece.root=p.body) (wn : G.WellNested) :
    weight f (combine p member ps names)=MCFG.value f (terminals p.terms)+(ps.map (weight f)).sum := by
  unfold weight combine
  rw [←erased,evaluate,entries_erased]
  have types : List.Forall₂ (fun A (ws : Tuple T) => ws.length=G.arity A) p.body
      (ps.map (fun r => evalTerms [] r.terms)) := by
    rw [←names]
    clear names
    induction ps with
    | nil => exact .nil
    | cons r ps ih => exact .cons (by simpa [evalTerms] using r.sound.1) ih
  rw [MCFG.terminal_contribution_formula f G.arity p _ (wn p member).1 types,MCFG.value_flatten_twice]
  congr 1
  simp only [List.map_map,Function.comp_def,erased]

@[simp] theorem boundary_weight (f : T→Nat) (A : N) (w : Tuple T) (d : G.Derives A w) :
    weight f (boundary A w d)=0 := by
  simp [weight,boundary,MCFG.variableTuple,terminals,Function.comp_def]

#print axioms owned
end WellNestedWordProblem.Quotient.RegionWeights
