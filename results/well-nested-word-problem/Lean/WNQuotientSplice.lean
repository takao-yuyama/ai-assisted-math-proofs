import WNQuotientRegionPartition

/-! Compose two open regions even when the outside consists of arbitrarily
many original productions. The rule used here is its literal symbolic
syntax; both name-typing and linearity come from its certified region. -/
namespace WellNestedWordProblem.Quotient.Splice
open WellNestedMCFG WellNestedWordProblem.Quotient.GrammarFragments WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.LinearPorts
  WellNestedWordProblem.Quotient.VariableBudget
variable {N T : Type} {G : Grammar T N}

def ruleOf (p : Piece G) : Rule T N := ⟨p.root,p.ports,p.terms⟩

def splice (p : Piece G) (xs : List (Piece G)) (names : xs.map Piece.root=p.ports) : Piece G where
  root := p.root
  ports := xs.flatMap Piece.ports
  terms := join (ruleOf p) (entries 0 xs)
  fills := xs.flatMap Piece.fills
  valid := fills_typed xs
  sound := by
    refine ⟨(MCFG.replaceTerms_length ..).trans p.sound.1,?_⟩
    intro args typed
    rw [evaluate]
    apply p.sound.2
    rw [←names]
    apply List.forall₂_map_right_iff.mpr
    have h : List.Forall₂ (Sound G (xs.flatMap Piece.ports)) (xs.map Piece.root) (entries 0 xs) := by
      simpa using entries_sound xs [] []
    exact h.imp (fun _ _ hh => hh.2 args typed)

theorem output_splice (p : Piece G) (xs : List (Piece G)) (h : xs.map Piece.root=p.ports) :
    output (splice p xs h)=evalTerms (xs.map output) p.terms := by
  change evalTerms (xs.flatMap Piece.fills) (join (ruleOf p) (entries 0 xs))=_
  rw [evaluate]
  exact congrArg (fun args => evalTerms args p.terms) (by simpa using entries_eval xs [] [])

theorem linear_splice (p : Piece G) (xs : List (Piece G)) (h : xs.map Piece.root=p.ports)
    (lp : Linear p) (lx : ∀x∈xs,Linear x) : Linear (splice p xs h) := by
  have widths (rs : List (Piece G)) (o : Nat) :
      List.Forall₂ (fun A (qs : List (Term T)) => qs.length=G.arity A) (rs.map Piece.root) (entries o rs) := by
    induction rs generalizing o with
    | nil => exact .nil
    | cons a as ih => exact .cons ((MCFG.replaceTerms_length ..).trans a.sound.1) (ih _)
  exact (join_perm G.arity (ruleOf p) lp _ (by simpa only [ruleOf,←h] using widths xs 0)).trans (entry_linear xs 0 lx)

def literal (A : N) (ws : Tuple T) (d : G.Derives A ws) : Piece G where
  root := A
  terms := ws.map (List.map Sum.inl)
  ports := []
  fills := []
  valid := .nil
  sound := by
    refine ⟨by simpa using d.arity,?_⟩
    intro args _
    simpa [evalTerms,List.map_map,List.flatMap_map,Function.comp_def,evalSymbol,List.flatMap_singleton'] using d

@[simp] theorem literal_out (A : N) (ws : Tuple T) (d : G.Derives A ws) : output (literal A ws d)=ws := by
  simp [output,literal,evalTerms,List.map_map,List.flatMap_map,Function.comp_def,evalSymbol,List.flatMap_singleton']

@[simp] theorem literal_lin (A : N) (ws : Tuple T) (d : G.Derives A ws) : Linear (literal A ws d) := by
  simp [literal,Linear,vars,bodyVariables,List.filterMap_map,Function.comp_def]

#print axioms linear_splice
end WellNestedWordProblem.Quotient.Splice
