import WNQuotientPhysicalSlots

/-! The record of a region tree fixes the owner, literal-slot number,
and offset of every terminal position, in final output order. Addresses
list child indices from the selected region towards the root. -/
namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.SlotTemplate (shape)
variable {N T A B:Type} {G:Grammar T N}

inductive Same : Tree G→Tree G→Prop where
  | node {p q:Piece G} {c d:List (Tree G)}
      (roots:p.root=q.root) (ports:p.ports=q.ports) (shapes:shape p.terms=shape q.terms)
      (lengths:(slots p).map List.length=(slots q).map List.length)
      (children:List.Forall₂ Same c d) : Same (.node p c) (.node q d)

abbrev Address := List ℕ
abbrev Position := Address×ℕ×ℕ
abbrev Tagged (A:Type) := Position×A

def cmap (f:A→B) (r:Tuple A) : Tuple B := r.map (List.map f)

def component (atSlot:ℕ→List A) (args:List (Tuple A)) (o:ℕ) : List Variable→List A
  | [] => atSlot o
  | v::vs => atSlot o++evalSymbol args (.inr v)++component atSlot args (o+1) vs

def assembleRows (atSlot:ℕ→List A) (args:List (Tuple A)) (o:ℕ) : List (List Variable)→Tuple A
  | [] => []
  | vs::more => component atSlot args o vs::assembleRows atSlot args (o+vs.length+1) more

private theorem var_map (f:A→B) (args:List (Tuple A)) (v:Variable) :
    (evalSymbol args (.inr v)).map f=evalSymbol (args.map (cmap f)) (.inr v) := by
  obtain ⟨i,j⟩ := v
  change ((args.getD i []).getD j []).map f=((args.map (cmap f)).getD i []).getD j []
  rw [show (args.map (cmap f)).getD i []=cmap f (args.getD i []) from WNPlane.getD_map _ _ _ []]
  exact (WNPlane.getD_map (List.map f) _ _ []).symm

theorem map_rows (f:A→B) (atSlot:ℕ→List A) (args:List (Tuple A)) (o:ℕ) (sh:List (List Variable)) :
    cmap f (assembleRows atSlot args o sh)=assembleRows (fun i => (atSlot i).map f) (args.map (cmap f)) o sh := by
  have one (vs:List Variable) (n:ℕ) : (component atSlot args n vs).map f=
      component (fun i => (atSlot i).map f) (args.map (cmap f)) n vs := by
    induction vs generalizing n with
    | nil => rfl
    | cons v vs ih => simp only [component,List.map_append,var_map,ih]
  induction sh generalizing o with
  | nil => rfl
  | cons vs more ih => exact congrArg₂ List.cons (one vs o) (ih _)

theorem abstract_rows (atSlot:ℕ→List A) (args:List (Tuple A)) (o:ℕ) (sh:List (List Variable)) :
    assembleRows atSlot args o sh=(WellNestedWordProblem.Quotient.SlotTemplate.form args o sh).map (WellNestedWordProblem.Quotient.SlotTemplate.place atSlot) := by
  have one (vs:List Variable) (n:ℕ) : component atSlot args n vs=WellNestedWordProblem.Quotient.SlotTemplate.place atSlot (WellNestedWordProblem.Quotient.SlotTemplate.skeleton args n vs) := by
    induction vs generalizing n with
    | nil => simp [component,WellNestedWordProblem.Quotient.SlotTemplate.skeleton,WellNestedWordProblem.Quotient.SlotTemplate.place]
    | cons v vs ih => simp [component,WellNestedWordProblem.Quotient.SlotTemplate.skeleton,WellNestedWordProblem.Quotient.SlotTemplate.place,List.flatMap_map,List.singleton,ih,List.append_assoc]
  induction sh generalizing o with
  | nil => rfl
  | cons vs more ih => exact congrArg₂ List.cons (one vs o) (ih _)

theorem terminal_rows (p:Piece G) (args:List (Tuple T)) :
    assembleRows (fun j => (slots p).getD j []) args 0 (shape p.terms)=evalTerms args p.terms :=
  (abstract_rows ..).trans (WellNestedWordProblem.Quotient.SlotTemplate.donor p _ rfl args)

def stamp (address:Address) (slot offset:ℕ) : List A→List (Tagged A)
  | [] => []
  | x::w => ((address,slot,offset),x)::stamp address slot (offset+1) w

theorem stamp_map (f:A→B) (address:Address) (slot offset:ℕ) (w:List A) :
    (stamp address slot offset w).map (Prod.map id f)=stamp address slot offset (w.map f) := by
  induction w generalizing offset with | nil => rfl | cons x w ih => exact congrArg (_::·) (ih _)

theorem stamp_values (address:Address) (slot offset:ℕ) (w:List A) :
    (stamp address slot offset w).map Prod.snd=w := by
  induction w generalizing offset with | nil => rfl | cons x w ih => exact congrArg (_::·) (ih _)

mutual
def paint (address:Address) : Tree G→Tuple (Tagged T)
  | .node p cs => assembleRows (fun j => stamp address j 0 ((slots p).getD j [])) (paintList address 0 cs) 0 (shape p.terms)
def paintList (address:Address) (i:ℕ) : List (Tree G)→List (Tuple (Tagged T))
  | [] => []
  | t::ts => paint (i::address) t::paintList address (i+1) ts
end

#print axioms map_rows
#print axioms terminal_rows
end WellNestedWordProblem.Quotient.ChartPositions
