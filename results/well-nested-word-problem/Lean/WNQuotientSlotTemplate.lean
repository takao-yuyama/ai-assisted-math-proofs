import WNQuotientLiteralSlots

/-! Name every literal run by its offset in the finite list of slots.
All other symbols belong to the receiver's hole subtrees. The resulting
template depends only on the order of variables in each component and
on the receiver's fillers; it also renders a donor's literal runs. -/
namespace WellNestedWordProblem.Quotient.SlotTemplate
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.LiteralSlots
variable {T N X : Type} {G : Grammar T N}

def place (f : Nat→List T) : List (T⊕Nat)→List T :=
  List.flatMap (Sum.elim List.singleton f)

def skeleton (args : List (Tuple T)) (offset : Nat) : List Variable→List (T⊕Nat)
  | [] => [.inr offset]
  | v::vs => .inr offset :: (evalSymbol args (.inr v)).map Sum.inl++skeleton args (offset+1) vs

def shape (ts : List (Term T)) := ts.map (fun t => (split t).after.map Prod.fst)

def form (args : List (Tuple T)) (o : Nat) : List (List Variable)→List (List (T⊕Nat))
  | [] => []
  | vs::rest => skeleton args o vs::form args (o+vs.length+1) rest

def agrees (f : Nat→X) (o : Nat) : List X→Prop
  | [] => True
  | a::as => f o=a ∧ agrees f (o+1) as

theorem agrees_append (f : Nat→X) (o : Nat) (xs ys : List X) :
    agrees f o (xs++ys) ↔ agrees f o xs ∧ agrees f (o+xs.length) ys := by
  induction xs generalizing o with
  | nil => simp [agrees]
  | cons a as ih => simp [agrees,ih,and_assoc,Nat.add_assoc,Nat.add_comm 1]

theorem records (pre xs post : List (List T)) :
    agrees (fun i => (pre++xs++post).getD i []) pre.length xs := by
  induction xs generalizing pre with
  | nil => trivial
  | cons a as ih =>
    constructor
    · simp [List.append_assoc,List.getD]
    · simpa [List.append_assoc] using ih (pre++[a])

theorem component (args : List (Tuple T)) (o : Nat) (f : Nat→List T) (c : Component T) (ok : agrees f o (runs c)) :
    place f (skeleton args o (c.after.map Prod.fst))=render args c := by
  rcases c with ⟨a,seq⟩
  induction seq generalizing a o with
  | nil => simpa [place,skeleton,render] using ok.1
  | cons first rest ih =>
    rcases first with ⟨v,w⟩
    have after := ih (o+1) w ok.2
    simp only [runs] at ok
    simp only [List.map_cons,skeleton,place,List.flatMap_cons,List.flatMap_append,Sum.elim_inr,List.flatMap_map,
       List.singleton,Sum.elim_inl,List.flatMap_singleton',ok.1]
    simpa only [place,render,List.flatMap_cons,List.append_assoc] using
      congrArg (fun tail => a++(evalSymbol args (.inr v)++tail)) after

theorem tuple (args : List (Tuple T)) (o : Nat) (f : Nat→List T) (ts : List (Term T))
    (ok : agrees f o (ts.flatMap (fun t => runs (split t)))) :
    (form args o (shape ts)).map (place f)=evalTerms args ts := by
  induction ts generalizing o with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,agrees_append] at ok
    simp only [shape,List.map_cons,form,evalTerms]
    rw [component args o f (split t) ok.1,assemble_component]
    congr 1
    simpa only [runs,List.length_cons,List.length_map,Nat.add_assoc,shape,evalTerms] using ih _ ok.2

theorem donor (p : Piece G) (sh : List (List Variable)) (h : shape p.terms=sh) (args : List (Tuple T)) :
    (form args 0 sh).map (place (fun i => (slots p).getD i []))=evalTerms args p.terms := by
  rw [←h]; apply tuple
  simpa [slots] using (records [] (slots p) [])

#print axioms donor
end WellNestedWordProblem.Quotient.SlotTemplate
