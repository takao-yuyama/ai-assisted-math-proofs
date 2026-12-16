import WNQuotientChartPositions
import WNQuotientSketchBounds

/-! Record every literal slot as one indivisible token, including an
empty slot. At a linear cut every region contributes its own tokens
exactly once and all child tokens pass on exactly once. -/
namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.SlotTemplate (place form skeleton shape)
open WellNestedWordProblem.Quotient.LinearPorts (Linear)
open WellNestedWordProblem.Quotient.Routing (run fetch)
variable {N T A B:Type} {G:Grammar T N}

abbrev Run (T:Type) := Address×ℕ×List T

def atom (addr:Address) (p:Piece G) (j:ℕ) : Run T := (addr,j,(slots p).getD j [])
def allRuns (addr:Address) (p:Piece G) := (List.range (slots p).length).map (atom addr p)

mutual
def trace (addr:Address) : Tree G→Tuple (Run T)
  | .node p ts => assembleRows (fun j=>[atom addr p j]) (traceList addr 0 ts) 0 (shape p.terms)
def traceList (addr:Address) (i:ℕ) : List (Tree G)→List (Tuple (Run T))
  | [] => []
  | t::ts => trace (i::addr) t::traceList addr (i+1) ts
end

mutual
def inventory (addr:Address) : Tree G→List (Run T)
  | .node p ts => allRuns addr p++inventoryList addr 0 ts
def inventoryList (addr:Address) (i:ℕ) : List (Tree G)→List (Run T)
  | [] => []
  | t::ts => inventory (i::addr) t++inventoryList addr (i+1) ts
end

theorem row_count (atSlot:ℕ→List A) (args:List (Tuple A)) (o:ℕ) (sh:List (List Variable)) :
    (assembleRows atSlot args o sh).length=sh.length := by
  induction sh generalizing o with | nil => rfl | cons vs sh ih => exact congrArg Nat.succ (ih _)

theorem trace_arity (addr:Address) (t:Tree G) : (trace addr t).length=G.arity (payload t).root := by
  cases t with | node p ts => exact (row_count ..).trans ((List.length_map _).trans p.sound.1)

private theorem separate (f:ℕ→A) (l:List (A⊕ℕ)) :
    (place (fun i=>[f i]) l).Perm ((WellNestedWordProblem.Quotient.PhysicalSlots.ids l).map f++l.filterMap Sum.getLeft?) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a with
    | inl x => exact (ih.cons x).trans List.perm_middle.symm
    | inr i => exact ih.cons (f i)

private theorem erased (args:List (Tuple A)) (o:ℕ) (sh:List (List Variable)) :
    (form args o sh).flatten.filterMap Sum.getLeft?=(run args sh).flatten := by
  have one (k:ℕ) (vs:List Variable) : (skeleton args k vs).filterMap Sum.getLeft?=vs.flatMap (fetch args) := by
    induction vs generalizing k with
    | nil => rfl
    | cons v vs ih =>
      change (((evalSymbol args (.inr v)).map Sum.inl)++skeleton args (k+1) vs).filterMap Sum.getLeft?=_
      simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.getLeft?,
        List.flatMap_cons,ih]
      simp [evalSymbol,fetch]
  induction sh generalizing o with
  | nil => rfl
  | cons vs sh ih =>
    change (skeleton args o vs++(form args (o+vs.length+1) sh).flatten).filterMap Sum.getLeft?=_
    rw [List.filterMap_append,one,ih]; rfl

theorem row_perm (addr:Address) (p:Piece G) (args:List (Tuple (Run T))) (lin:Linear p)
    (width:List.Forall₂ (fun A (w:Tuple (Run T))=>w.length=G.arity A) p.ports args) :
    (assembleRows (fun j=>[atom addr p j]) args 0 (shape p.terms)).flatten.Perm (allRuns addr p++args.flatten.flatten) := by
  let sh := shape p.terms
  let F := form args 0 sh
  have sep := separate (atom addr p) F.flatten
  have ids : WellNestedWordProblem.Quotient.PhysicalSlots.ids F.flatten=List.range (slots p).length := by
    change F.flatten.filterMap _=_
    rw [List.filterMap_flatten]
    change (F.map WellNestedWordProblem.Quotient.PhysicalSlots.ids).flatten=_
    rw [←List.flatMap_def,WellNestedWordProblem.Quotient.PhysicalSlots.ids_form,WellNestedWordProblem.Quotient.PhysicalSlots.shape_count,←List.range_eq_range']
  have core := WellNestedWordProblem.Quotient.SketchBounds.rule_perm G.arity (⟨p.root,p.ports,p.terms⟩:Rule T N) args lin width
  rw [ids] at sep
  have extra : F.flatten.filterMap Sum.getLeft?=(run args sh).flatten := erased .. 
  rw [extra] at sep
  rw [abstract_rows]
  have cat : ((F.map (place (fun j=>[atom addr p j]))).flatten)=place (fun j=>[atom addr p j]) F.flatten := by
    simp only [place,MCFG.Regroup.flatten_map_flatMap]
  exact cat ▸ sep.trans (core.append_left (allRuns addr p))

#print axioms row_perm
end WellNestedWordProblem.Quotient.ChartPositions
