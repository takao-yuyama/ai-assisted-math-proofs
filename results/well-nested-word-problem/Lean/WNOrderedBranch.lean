import WNPlaneContexts
import WNSiblingGap

/-! Ordered hole slots along a genuine branch of a well-nested grammar.
Terminals and the yields of unselected children may insert arbitrary
material, while the selected child's slots occur once in their given order. -/
namespace WellNestedWordProblem.OrderedBranch
open WellNestedMCFG
open WNPlane.Contexts (mapWords block)
variable {T N : Type}

def indices (xs : Tuple (T⊕ℕ)) := xs.flatten.filterMap Sum.getRight?

def expand (t : T) := (Sum.inl t : T⊕ℕ)

def emit (i : ℕ) (args : List (Tuple T)) : Symbol T→List (T⊕ℕ)
  | .inl t => [.inl t]
  | .inr (k,j) => if k=i then [.inr j] else ((args.getD k []).getD j []).map expand

def layer (p : Rule T N) (i : ℕ) (args : List (Tuple T)) := mapWords (emit i args) p.terms

private theorem picks (i : ℕ) (args : List (Tuple T)) (l : List (Symbol T)) :
    (l.flatMap (emit i args)).filterMap Sum.getRight? =
      (((l.filterMap Sum.getRight?).filter (fun v => v.1 == i)).map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | inl t => exact ih
    | inr v =>
      rcases v with ⟨k,j⟩
      by_cases eq : k=i <;> simp [emit,eq,expand,ih,List.filterMap_map,Function.comp_def]

theorem layer_order {G : Grammar T N} (wn : G.WellNested) (p : Rule T N) (rule : p∈G.rules)
    (i : ℕ) (valid : i<p.body.length) (args : List (Tuple T)) :
    indices (layer p i args)=List.range (G.arity p.body[i]) := by
  unfold indices layer mapWords
  rw [MCFG.Regroup.flatten_map_flatMap,picks]
  have eq : p.terms.flatten.filterMap Sum.getRight? = vars p.terms := by
    unfold vars; congr 1; funext s; cases s <;> rfl
  rw [eq]; exact (wn p rule).2.1 i valid

/-- Substituting any new tuple for the selected child changes exactly that
entry of the list of right-hand-side yields. -/
theorem layer_plug (p : Rule T N) (i : ℕ) (args : List (Tuple T)) (live : i<args.length) (w : Tuple T) :
    WNPlane.Contexts.plug (layer p i args) w=evalTerms (args.set i w) p.terms := by
  unfold WNPlane.Contexts.plug layer
  rw [WNPlane.Contexts.map_comp]
  have symbol (s : Symbol T) : (emit i args s).flatMap (block (fun t => [t]) w)=evalSymbol (args.set i w) s := by
    cases s with
    | inl t => rfl
    | inr v =>
      rcases v with ⟨k,j⟩
      by_cases eq : k=i
      · subst k; simp [emit,block,evalSymbol,List.getD_eq_getElem?_getD,live]
      · simp [emit,eq,block,expand,List.flatMap_map,evalSymbol,List.getD_eq_getElem?_getD,List.getElem?_set_ne,Ne.symm eq]
  simp only [mapWords,evalTerms,symbol]

def compose (O I : Tuple (T⊕ℕ)) := mapWords (block (fun t => [Sum.inl t]) I) O

private theorem index_sub (O : List (T⊕ℕ)) (I : Tuple (T⊕ℕ)) :
    (O.flatMap (block (fun t => [Sum.inl t]) I)).filterMap Sum.getRight? =
      (O.filterMap Sum.getRight?).flatMap (fun j => (I.getD j []).filterMap Sum.getRight?) := by
  induction O with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | inl t => exact ih
    | inr n =>
      change ((I.getD n [] ++ _).filterMap Sum.getRight?) = (I.getD n []).filterMap Sum.getRight? ++ _
      rw [List.filterMap_append]; exact congrArg (List.append _) ih

theorem compose_order (O I : Tuple (T⊕ℕ)) (ordered : indices O=List.range I.length) :
    indices (compose O I)=indices I := by
  unfold compose indices mapWords
  rw [MCFG.Regroup.flatten_map_flatMap,index_sub,show O.flatten.filterMap Sum.getRight?=List.range I.length from ordered]
  have ord := MCFG.map_getD_range I []
  calc
    _ = (((List.range I.length).map (fun j => I.getD j [])).flatten).filterMap Sum.getRight? := by
      simp [List.filterMap_flatten,List.flatMap_def,Function.comp_def]
    _ = _ := by rw [ord]

def root (n : ℕ) : Tuple (T⊕ℕ) := [(List.range n).map Sum.inr]

theorem root_order (n : ℕ) : indices (root (T:=T) n)=List.range n := by simp [indices,root,Function.comp_def,Sum.getRight?]

inductive Branch (G : Grammar T N) : N→Tuple (T⊕ℕ)→Prop where
  | start : Branch G G.start (root (G.arity G.start))
  | step {p : Rule T N} {O : Tuple (T⊕ℕ)} (parent : Branch G p.head O) (rule : p∈G.rules)
      (i : ℕ) (hi : i<p.body.length) (args : List (Tuple T)) (derives : List.Forall₂ G.Derives p.body args) :
      Branch G p.body[i] (compose O (layer p i args))

theorem branch_order {G : Grammar T N} (wn : G.WellNested) {a : N} {O} (branch : Branch G a O) :
    indices O=List.range (G.arity a) := by
  induction branch with
  | start => exact root_order _
  | @step p O _ rule i hi args _ ih =>
    have len : (layer p i args).length=G.arity p.head := by simpa [layer,mapWords] using (G.valid p rule).1
    exact (compose_order _ _ (by rwa [len])).trans (layer_order wn p rule i hi args)

#print axioms layer_plug
#print axioms branch_order
end WellNestedWordProblem.OrderedBranch
