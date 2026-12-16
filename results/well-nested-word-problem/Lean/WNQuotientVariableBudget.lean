import WNQuotientRegionInterfaces

/-! Counting the exposed variable slots of a region directly in its
substitution terms. The bound uses the actual arities at its open holes
and is unaffected by the number of unmarked rules inside the region. -/
namespace WellNestedWordProblem.Quotient.VariableBudget
open WellNestedMCFG WellNestedWordProblem.Quotient.GrammarFragments WellNestedWordProblem.Quotient.RegionInterfaces
variable {N T : Type} {G : Grammar T N}

def Budget (p : Piece G) : Prop := (vars p.terms).length≤MCFG.value G.arity p.ports

private def vcomponents (ts : List (Term T)) : Tuple Variable := ts.map (fun t => vars [t])

private theorem vcomponents_flat (ts : List (Term T)) : (vcomponents ts).flatten=vars ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change vars [t]++(vcomponents ts).flatten=_
    rw [ih]; simp [vars]

private theorem lookup_vars (kids : List (List (Term T))) (v : Variable) :
    vars [lookup kids v]=(((kids.map vcomponents).getD v.1 []).getD v.2 []) := by
  rcases v with ⟨i,j⟩
  cases hi : kids[i]? with
  | none => simp [List.getD,lookup,hi,vars]
  | some ts => cases hj : ts[j]? <;> simp [List.getD,lookup,hi,hj,vcomponents,vars]

theorem join_perm (arity : N→Nat) (p : Rule T N) (nondelete : (vars p.terms).Perm (bodyVariables arity p.body))
    (kids : List (List (Term T))) (types : List.Forall₂ (fun A (ts : List (Term T)) => ts.length=arity A) p.body kids) :
    (vars (join p kids)).Perm (kids.flatMap vars) := by
  unfold join
  rw [MCFG.vars_replaceTerms]
  have perm := nondelete.flatMap (fun v _ => List.Perm.refl (vars [lookup kids v]))
  apply perm.trans
  have argument : List.Forall₂ (fun A (xs : Tuple Variable) => xs.length=arity A) p.body (kids.map vcomponents) :=
    List.forall₂_map_right_iff.mpr (types.imp (by intro A ts h; simpa [vcomponents] using h))
  have loaded : (bodyVariables arity p.body).flatMap (fun v => vars [lookup kids v])=(kids.map vcomponents).flatten.flatten := by
    simpa only [lookup_vars] using MCFG.eval_bodyVariables arity argument
  apply List.Perm.of_eq
  rw [loaded]
  clear loaded argument perm types
  induction kids with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.flatMap_cons,vcomponents_flat,ih]

private theorem small_flat {X Y : Type} (g : X→List Y) (xs : List X) (small : ∀x,(g x).length≤1) :
    (xs.flatMap g).length≤xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => have := small x; simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega

private theorem widen_bound (ts : List (Term T)) (o n : Nat) : (vars (widen o n ts)).length≤(vars ts).length := by
  unfold widen
  rw [MCFG.vars_replaceTerms]
  apply small_flat
  intro v
  by_cases b : v.1<n <;> simp [rename,vars,b]

private theorem entry_widths (as : List (Piece G)) (o : Nat) :
    List.Forall₂ (fun A (xs : List (Term T)) => xs.length=G.arity A) (as.map Piece.root) (entries o as) := by
  induction as generalizing o with
  | nil => exact .nil
  | cons r rs ih => exact .cons ((MCFG.replaceTerms_length ..).trans r.sound.1) (ih _)

private theorem entry_budget (as : List (Piece G)) (o : Nat) (h : ∀p∈as,Budget p) :
    ((entries o as).map (fun ts => (vars ts).length)).sum≤MCFG.value G.arity (as.flatMap Piece.ports) := by
  induction as generalizing o with
  | nil => simp [entries]
  | cons r rs ih =>
    have own := (widen_bound r.terms o r.ports.length).trans (h r (by simp))
    have kids := ih (o+r.ports.length) (fun p hp => h p (by simp [hp]))
    simp only [entries,List.map_cons,List.sum_cons,List.flatMap_cons,MCFG.value_append]
    exact Nat.add_le_add own kids

theorem combined (p : Rule T N) (hp : p∈G.rules) (ps : List (Piece G)) (heads : ps.map Piece.root=p.body)
    (wn : G.WellNested) (h : ∀r∈ps,Budget r) : Budget (combine p hp ps heads) := by
  change (vars (join p (entries 0 ps))).length≤_
  rw [(join_perm G.arity p (wn p hp).1 _ (heads ▸ entry_widths ps 0)).length_eq,List.length_flatMap]
  exact entry_budget ps 0 h

theorem stopped (A : N) (ws : Tuple T) (d : G.Derives A ws) : Budget (boundary A ws d) := by
  simp [Budget,boundary,MCFG.vars_variableTuple]

#print axioms combined
end WellNestedWordProblem.Quotient.VariableBudget
