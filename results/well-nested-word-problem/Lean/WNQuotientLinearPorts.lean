import WNQuotientVariableBudget

/-! The symbolic expansion of every open grammatical region contains
each component of every port exactly once. The port numbers are local
to the region and follow the order of its cut subtrees. -/
namespace WellNestedWordProblem.Quotient.LinearPorts
open WellNestedMCFG WellNestedWordProblem.Quotient.GrammarFragments WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.VariableBudget
variable {T N : Type} {G : Grammar T N}

def Linear (p : Piece G) : Prop := (vars p.terms).Perm (bodyVariables G.arity p.ports)

def numbered (arity : N→Nat) (o : Nat) (ports : List N) :=
  (ports.zipIdx o).flatMap (fun i => (List.range (arity i.1)).map (fun j => (i.2,j)))

theorem offset (arity : N→Nat) (o : Nat) (ports : List N) :
    numbered arity o ports=(bodyVariables arity ports).map (fun v => (o+v.1,v.2)) := by
  unfold numbered bodyVariables
  rw [List.zipIdx_eq_map_add (i:=o)]
  simp [List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem append (arity : N→Nat) (o : Nat) (xs ys : List N) :
    numbered arity o (xs++ys)=numbered arity o xs++numbered arity (o+xs.length) ys := by
  simp [numbered,List.zipIdx_append]

theorem widen_linear {p : Piece G} (lin : Linear p) (o : Nat) :
    (vars (widen o p.ports.length p.terms)).Perm (numbered G.arity o p.ports) := by
  unfold widen
  rw [MCFG.vars_replaceTerms,offset]
  apply (lin.flatMap (fun v _ => List.Perm.refl (vars [rename (T:=T) o p.ports.length v]))).trans
  apply List.Perm.of_eq
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro v h
  simp [rename,vars,mem_bodyVariables_lt G.arity p.ports h]

theorem entry_linear (ps : List (Piece G)) (o : Nat) (good : ∀p∈ps,Linear p) :
    ((entries o ps).flatMap vars).Perm (numbered G.arity o (ps.flatMap Piece.ports)) := by
  induction ps generalizing o with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.flatMap_cons,append]
    exact (widen_linear (good p (by simp)) o).append (ih _ (fun q h => good q (by simp [h])))

theorem combined (p : Rule T N) (hp : p∈G.rules) (ps : List (Piece G)) (heads : ps.map Piece.root=p.body)
    (wn : G.WellNested) (h : ∀r∈ps,Linear r) : Linear (combine p hp ps heads) := by
  have widths (rs : List (Piece G)) (o : Nat) :
      List.Forall₂ (fun A (xs : List (Term T)) => xs.length=G.arity A) (rs.map Piece.root) (entries o rs) := by
    induction rs generalizing o with
    | nil => exact .nil
    | cons r rs ih => exact .cons ((MCFG.replaceTerms_length ..).trans r.sound.1) (ih _)
  exact (join_perm G.arity p (wn p hp).1 _ (heads ▸ widths ps 0)).trans (entry_linear ps 0 h)

theorem stopped (A : N) (ws : Tuple T) (d : G.Derives A ws) : Linear (boundary A ws d) := by
  simp [Linear,boundary,MCFG.vars_variableTuple,bodyVariables,List.zipIdx]

theorem budget_of_linear {p : Piece G} (lin : Linear p) : Budget p := by
  change _≤_
  have counts (o : Nat) (ns : List N) : (numbered G.arity o ns).length=MCFG.value G.arity ns := by
    induction ns generalizing o with
    | nil => rfl
    | cons A ns ih =>
      have step : numbered G.arity o (A::ns)=(List.range (G.arity A)).map (fun j => (o,j))++numbered G.arity (o+1) ns := rfl
      simp [step,ih]
  exact (lin.length_eq.trans (counts 0 p.ports)).le

#print axioms combined
end WellNestedWordProblem.Quotient.LinearPorts
