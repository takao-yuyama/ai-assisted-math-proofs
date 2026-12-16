import WNQuotientPeriodicTypes

/-! Component routing after erasing all terminal letters. Routing
commutes with nested substitution and consumes disjoint runs of
open ports in the order of the daughter derivations. -/
namespace WellNestedWordProblem.Quotient.Routing
open WellNestedMCFG WellNestedWordProblem.Quotient.GrammarFragments WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.SlotTemplate
variable {T N X Y : Type} {G : Grammar T N}

abbrev Shape := List (List Variable)
def fetch (args : List (Tuple X)) (v : Variable) := (args.getD v.1 []).getD v.2 []
def run (args : List (Tuple X)) (sh : Shape) := sh.map (List.flatMap (fetch args))

@[simp] theorem run_size (args : List (Tuple X)) (sh : Shape) : (run args sh).length=sh.length := by simp [run]
@[simp] theorem shape_size (ts : List (Term T)) : (shape ts).length=ts.length := by simp [shape]

theorem shape_one (t : Term T) : (WellNestedWordProblem.Quotient.LiteralSlots.split t).after.map Prod.fst=vars [t] := by
  simpa [shape] using WellNestedWordProblem.Quotient.PeriodicTypes.shape_flat [t]

theorem lookup_shape (kids : List (List (Term T))) (v : Variable) :
    vars [lookup kids v]=fetch (kids.map shape) v := by
  obtain ⟨i,j⟩ := v
  cases h : kids[i]? with
  | none => simp [lookup,fetch,List.getD,h,vars]
  | some ts => cases g : ts[j]? <;> simp [fetch,lookup,List.getD,h,g,shape,shape_one,vars]

theorem shape_replace (f : Variable→Term T) (ts : List (Term T)) :
    shape (MCFG.replaceTerms f ts)=(shape ts).map (List.flatMap (fun v => vars [f v])) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (WellNestedWordProblem.Quotient.LiteralSlots.split _).after.map Prod.fst::shape (MCFG.replaceTerms f ts)=_::_
    exact congrArg₂ List.cons ((shape_one _).trans ((MCFG.vars_replaceTerms f [t]).trans
      (congrArg (List.flatMap (fun v => vars [f v])) (shape_one t).symm))) ih

theorem shape_join (p : Rule T N) (kids : List (List (Term T))) :
    shape (join p kids)=run (kids.map shape) (shape p.terms) := by
  simp only [join,shape_replace,lookup_shape,run]

theorem assoc (args : List (Tuple X)) (kids : List Shape) (sh : Shape) :
    run args (run kids sh)=run (kids.map (run args)) sh := by
  unfold run
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  change (t.flatMap (fetch kids)).flatMap (fetch args)=_
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro ⟨i,j⟩ _
  cases h : kids[i]? with
  | none => simp [fetch,List.getD,h]
  | some ts => cases g : ts[j]? <;> simp [fetch,List.getD,h,g]

def shift (o n : Nat) (sh : Shape) : Shape :=
  sh.map (List.flatMap (fun v => if v.1<n then [(o+v.1,v.2)] else []))

theorem widened (o n : Nat) (ts : List (Term T)) : shape (widen o n ts)=shift o n (shape ts) := by
  rw [widen,shape_replace]; unfold shift
  congr 1; funext vs; apply List.flatMap_congr
  intro v _; by_cases h : v.1<n <;> simp [rename,vars,h]

theorem run_shift (args : List (Tuple X)) (o n : Nat) (sh : Shape) :
    run args (shift o n sh)=run ((args.drop o).take n) sh := by
  unfold run shift; rw [List.map_map]; apply List.map_congr_left
  intro vs _
  change (vs.flatMap _).flatMap _=_
  rw [List.flatMap_assoc]; apply List.flatMap_congr
  intro ⟨i,j⟩ _; by_cases h : i<n <;> simp [h,fetch,List.getD,List.getElem?_drop]

def children (args : List (Tuple X)) : List (Piece G)→List (Tuple X)
  | [] => []
  | p::ps => run (args.take p.ports.length) (shape p.terms)::children (args.drop p.ports.length) ps

theorem entries_semantics (args : List (Tuple X)) (o : Nat) (ps : List (Piece G)) :
    ((entries o ps).map shape).map (run args)=children (args.drop o) ps := by
  induction ps generalizing o with
  | nil => rfl
  | cons p ps ih => simp only [entries,List.map_cons,widened,run_shift,children,ih,List.drop_drop]

theorem combined (args : List (Tuple X)) (p : Rule T N) (hp : p∈G.rules) (ps : List (Piece G)) (h : ps.map Piece.root=p.body) :
    run args (shape (combine p hp ps h).terms)=run (children args ps) (shape p.terms) := by
  change run args (shape (join p (entries 0 ps)))=_
  rw [shape_join,assoc,entries_semantics,List.drop_zero]

#print axioms combined
end WellNestedWordProblem.Quotient.Routing
