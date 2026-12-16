import WNQuotientFocus
import WNQuotientSlotTemplate

/-! Read the selected region in final word order. The scalar variables
of the exterior template stand precisely for its movable literal runs.
Replacing them keeps all other positions of the receiving derivation. -/
namespace WellNestedWordProblem.Quotient.PhysicalSlots
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.Splice WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.Focus WellNestedWordProblem.Quotient.SlotTemplate
variable {T N X : Type} {G : Grammar T N}

def scan (inside : Tuple (T⊕Nat)) : Symbol T→List (T⊕Nat)
  | .inl a => [.inl a]
  | .inr v => evalSymbol [inside] (.inr v)

def template (p exterior : Piece G) :=
  let inside := form p.fills 0 (shape p.terms)
  exterior.terms.map (List.flatMap (scan inside))

theorem scan_place (f : Nat→List T) (inside : Tuple (T⊕Nat)) (a : Symbol T) :
    place f (scan inside a)=evalSymbol [inside.map (place f)] a := by
  rcases a with t|⟨i,j⟩
  · rfl
  · cases i with
    | zero => cases h : inside[j]? <;> simp [scan,place,evalSymbol,List.getD,h]
    | succ i => simp [scan,place,evalSymbol,List.getD]

theorem actual (p ext : Piece G) (d : Piece G) (same : shape d.terms=shape p.terms) :
    (template p ext).map (place (fun i => (slots d).getD i []))=evalTerms [evalTerms p.fills d.terms] ext.terms := by
  let f := fun i => (slots d).getD i []
  let inside := form p.fills 0 (shape p.terms)
  have ins : inside.map (place f)=evalTerms p.fills d.terms := donor d _ same p.fills
  change (ext.terms.map (List.flatMap (scan inside))).map (place f)=_
  rw [←ins]
  simp only [List.map_map,evalTerms,Function.comp_def]
  apply List.map_congr_left
  intro t _
  simp only [place,List.flatMap_assoc]
  apply List.flatMap_congr
  intro a _; exact scan_place f inside a

theorem accepts (p ext top d : Piece G) (c : Around p top ext)
    (typed : d.root=p.root) (boundary : d.ports=p.ports) (same : shape d.terms=shape p.terms) :
    G.Derives top.root ((template p ext).map (place (fun i => (slots d).getD i []))) := by
  rw [actual _ _ _ same]
  exact swap c typed boundary

def ids (w : List (X⊕Nat)) := w.filterMap (Sum.elim (fun _ => none) some)

private theorem ids_scan (inside : Tuple (T⊕Nat)) (ts : List (Term T)) :
    ids ((ts.map (List.flatMap (scan inside))).flatten)=(vars ts).flatMap (fun v => ids (evalSymbol [inside] (.inr v))) := by
  rw [MCFG.Regroup.flatten_map_flatMap]
  unfold ids vars
  induction ts.flatten with
  | nil => rfl
  | cons a as ih => cases a with
    | inl a => exact ih
    | inr v => simp [scan,ih]

private theorem ids_getD (inside : Tuple (T⊕Nat)) (v : Variable) :
    ids (evalSymbol [inside] (.inr v))=evalSymbol [inside.map ids] (.inr v) := by
  obtain ⟨i,j⟩ := v
  cases i <;> cases h : inside[j]? <;> simp [ids,evalSymbol,List.getD,h]

private theorem ids_skeleton (args : List (Tuple T)) (o : Nat) (vs : List Variable) :
    ids (skeleton args o vs)=List.range' o (vs.length+1) := by
  induction vs generalizing o with
  | nil => simp [ids,skeleton,List.range'_succ]
  | cons v vs ih =>
    have step : ids (skeleton args o (v::vs))=o::ids (skeleton args (o+1) vs) := by
      simp [ids,skeleton,List.filterMap_map,Function.comp_def]
    rw [step,ih]
    rfl

theorem ids_form (args : List (Tuple T)) (o : Nat) (sh : List (List Variable)) :
    (form args o sh).flatMap ids=List.range' o ((sh.map (fun t => t.length+1)).sum) := by
  induction sh generalizing o with
  | nil => rfl
  | cons t ts ih =>
    simp only [form,List.flatMap_cons,ids_skeleton,ih,List.map_cons,List.sum_cons]
    simpa only [Nat.one_mul,Nat.add_assoc] using (List.range'_append (s:=o) (m:=t.length+1) (n:=(ts.map (fun t => t.length+1)).sum) (step:=1))

theorem shape_count (p : Piece G) :
    ((shape p.terms).map (fun t => t.length+1)).sum=(slots p).length := by
  simp [slots,shape,List.length_flatMap,List.map_map,Function.comp_def,runs]

theorem occurs_once (p top ext : Piece G) (c : Around p top ext) :
    (ids (template p ext).flatten).Perm (List.range ((slots p).length)) := by
  let inside := form p.fills 0 (shape p.terms)
  change (ids ((ext.terms.map (List.flatMap (scan inside))).flatten)).Perm _
  rw [ids_scan]
  have lp := c.linear.flatMap (fun v _ => List.Perm.refl (ids (evalSymbol [inside] (.inr v))))
  apply lp.trans
  apply List.Perm.of_eq
  rw [c.port]
  have dim (sh : List (List Variable)) (o : Nat) : (form p.fills o sh).length=sh.length := by
    induction sh generalizing o with | nil => rfl | cons a as ih => simp [form,ih]
  have one : List.Forall₂ (fun A (ws : Tuple Nat) => ws.length=G.arity A) [p.root] [inside.map ids] := by
    exact .cons (by simpa [inside,dim,shape] using p.sound.1) .nil
  simp only [ids_getD]
  change (bodyVariables G.arity [p.root]).flatMap (fun v => (([inside.map ids]:List (Tuple Nat)).getD v.1 []).getD v.2 [])=_
  rw [MCFG.eval_bodyVariables G.arity one]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,←List.flatMap_def]
  rw [show inside=form p.fills 0 (shape p.terms) from rfl,ids_form,shape_count,List.range_eq_range']

#print axioms accepts
#print axioms occurs_once
end WellNestedWordProblem.Quotient.PhysicalSlots
