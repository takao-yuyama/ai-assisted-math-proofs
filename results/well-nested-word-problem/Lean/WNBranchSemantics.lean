import WNOrderedBranch

/-! Substituting any derivable tuple at the end of a grammatical branch
produces a word in the original grammar. Replacing a whole sibling tuple
therefore preserves acceptance in every genuine outside context. -/
namespace WellNestedWordProblem.OrderedBranch
open WellNestedMCFG
open WNPlane.Contexts (block mapWords plug)
variable {T N : Type}

def render (O : Tuple (T⊕ℕ)) (w : Tuple T) := O.flatten.flatMap (block (fun t => [t]) w)

theorem render_compose (O I : Tuple (T⊕ℕ)) (w : Tuple T) :
    render (compose O I) w=render O (plug I w) := by
  unfold render compose mapWords
  rw [MCFG.Regroup.flatten_map_flatMap,List.flatMap_assoc]
  congr 1
  funext s
  cases s with
  | inl t => rfl
  | inr i =>
    exact (WNPlane.getD_map (List.flatMap (block (fun t => [t]) w)) I i []).symm

theorem replace_arg {R : N→T→Prop} {ns : List N} {args : List T}
    (h : List.Forall₂ R ns args) (i : ℕ) (hi : i<ns.length) (w : T) (good : R ns[i] w) :
    List.Forall₂ R ns (args.set i w) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons first rest ih =>
    cases i with
    | zero => exact .cons good rest
    | succ i => exact .cons first (ih i (by simpa using hi) good)

theorem accepts {G : Grammar T N} {a : N} {O} (branch : Branch G a O) (w : Tuple T)
    (ok : G.Derives a w) : render O w∈G.language := by
  induction branch generalizing w with
  | start =>
    have len : w.length=1 := ok.arity.trans G.start_arity
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp len
    simpa [Grammar.language,render,root,G.start_arity,block] using ok
  | @step p O _ rule i hi args rel ih =>
    rw [render_compose,layer_plug p i args (by simpa only [←rel.length_eq] using hi)]
    exact ih _ (.step p rule _ (replace_arg rel i hi w ok))

def scope (O : Tuple (T⊕ℕ)) (p : Rule T N) : List (Symbol T) :=
  O.flatten.flatMap (block (fun t => [Sum.inl t]) p.terms)

theorem scope_eval (O : Tuple (T⊕ℕ)) (p : Rule T N) (args : List (Tuple T)) :
    (scope O p).flatMap (evalSymbol args)=render O (evalTerms args p.terms) := by
  unfold scope render
  rw [List.flatMap_assoc]
  congr 1
  funext s
  cases s with
  | inl t => rfl
  | inr i =>
    exact (WNPlane.getD_map (List.flatMap (evalSymbol args)) p.terms i []).symm

private theorem projected {U : Type} (o : List (T⊕ℕ)) (rs : Tuple U) (emit : T→List U)
    (filter : U→Option ℕ) (empty : ∀ t,(emit t).filterMap filter=[]) :
    (o.flatMap (block emit rs)).filterMap filter=
      (o.filterMap Sum.getRight?).flatMap (fun i => (rs.getD i []).filterMap filter) := by
  induction o with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | inl t =>
      change ((emit t++_).filterMap filter)=_
      rw [List.filterMap_append,empty,List.nil_append]
      exact ih
    | inr i =>
      change ((rs.getD i []++_).filterMap filter)=_
      rw [List.filterMap_append]; exact congrArg (List.append _) ih

theorem scope_children {G : Grammar T N} (wn : G.WellNested) {p : Rule T N} (rule : p∈G.rules)
    {O} (branch : Branch G p.head O) :
    ((scope O p).map WellNestedWordProblem.SiblingGap.child).filterMap id =
      (p.terms.flatten.map WellNestedWordProblem.SiblingGap.child).filterMap id := by
  have ord : O.flatten.filterMap Sum.getRight?=List.range p.terms.length := by
    rw [(G.valid p rule).1]; exact branch_order wn branch
  simp only [scope,List.filterMap_map,Function.id_comp]
  rw [projected _ _ _ _ (fun _ => rfl),ord]
  have order := MCFG.map_getD_range p.terms []
  calc
    _ = (((List.range p.terms.length).map (fun j => p.terms.getD j [])).flatten).filterMap WellNestedWordProblem.SiblingGap.child := by
      simp [List.filterMap_flatten,List.flatMap_def,Function.comp_def]
    _ = _ := by rw [order]

theorem branch_interval {G : Grammar T N} (wn : G.WellNested) {p : Rule T N} (rule : p∈G.rules)
    {O} (branch : Branch G p.head O) {a b : ℕ} (ne : a≠b) :
    WellNestedWordProblem.SiblingGap.Isolate WellNestedWordProblem.SiblingGap.child (some a) (some b) (scope O p) ∨
    WellNestedWordProblem.SiblingGap.Isolate WellNestedWordProblem.SiblingGap.child (some b) (some a) (scope O p) := by
  have avoid (i j : ℕ) (diff : i≠j)
      (bad : [some i,some j,some i,some j].Sublist ((scope O p).map WellNestedWordProblem.SiblingGap.child)) : False := by
    have bad' := bad.filterMap id
    rw [scope_children wn rule branch,WellNestedWordProblem.SiblingGap.projected] at bad'
    exact (wn p rule).noAlternation i j diff bad'
  exact WellNestedWordProblem.SiblingGap.circular_interval _ (by simpa using ne) _ (avoid a b ne) (avoid b a ne.symm)

#print axioms accepts
#print axioms branch_interval
end WellNestedWordProblem.OrderedBranch
