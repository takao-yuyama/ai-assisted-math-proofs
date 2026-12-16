import WNPlaneSyllableParser

/-! Encode each successful tuple derivation, including all its child
tuples, in the binary annotated presentation. -/
namespace WNPlane.SyllableParser
open WellNestedMCFG TreeAdjoiningLanguages.HeadFiniteFibers WellNestedWordProblem.ParikhTrees
open SyllableSpans SyllableTrace SyllableRule
variable {A B N M : Type} [AddCommMonoid M] [Finite B]
variable (G : Grammar A N) (f : B→A) (edge : B→Trace) (φ : Span→M)

def nodeValue : Label G→M
  | (.inr none,s) => WellNestedWordProblem.MCFG.value φ s.tail
  | _ => 0

def Model (q : Label G) (x : M) := ∃t : TreeAdjoiningLanguages.HeadFiniteFibers.Tree (Label G),
  TreeAdjoiningLanguages.HeadFiniteFibers.Valid (grammar G f edge) t ∧ tag t=q ∧ treeWeight (nodeValue G φ) t=x

omit [Finite B] in
private theorem one_leaf {q : Label G} (h : Leaf G q) : Model G f edge φ q (nodeValue G φ q) :=
  ⟨.leaf q 0 0,⟨h,rfl,rfl⟩,rfl,by simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,labels]⟩

omit [Finite B] in
private theorem one_fork {q l r : Label G} {x y : M} (h : Fork G f edge q l r)
    (hl : Model G f edge φ l x) (hr : Model G f edge φ r y) :
    Model G f edge φ q (nodeValue G φ q+(x+y)) := by
  obtain ⟨a,va,ta,rfl⟩ := hl; obtain ⟨b,vb,tb,rfl⟩ := hr
  refine ⟨.fork q a b,⟨?_,va,vb⟩,rfl,by simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,labels]⟩
  change Fork G f edge q (tag a) (tag b)
  rw [ta,tb]; exact h

omit [Finite B] in
private theorem lit_map (f : B→A) (ts : List (Term B)) : terminals (onTerms f ts)=(terminals ts).map f := by
  have flat (ls : List (Term B)) : (onTerms f ls).flatten=ls.flatten.map (onSym f) := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      change x.map _ ++ (onTerms f xs).flatten=(x++xs.flatten).map _
      rw [List.map_append,ih]
  unfold terminals
  rw [flat,List.filterMap_map,List.map_filterMap]
  apply List.filterMap_congr
  intro s _; cases s <;> rfl

def clean (s : List Trace) := ∀t∈s,t≠.bad
def charges (φ : Span→M) (edge : B→Trace) (b : B) := φ (mark (edge b))

theorem arg_sizes {ns : List N} {ws : List (Tuple B)} (der : List.Forall₂ (liftGrammar G f).Derives ns ws) :
    (ws.map (tuple edge)).map List.length=ns.map G.arity := by
  induction der with
  | nil => rfl
  | cons a _ ih => simp [tuple,ih,a.arity,liftGrammar]

theorem forward (wn : G.WellNested) (ed : ∀b,edge b≠.bad→SyllableTrace.Valid (edge b))
    {a : N} {ws : Tuple B} (der : (liftGrammar G f).Derives a ws) (readable : clean (tuple edge ws)) :
    Model G f edge φ (name G a (tuple edge ws)) (WellNestedWordProblem.MCFG.value (charges φ edge) ws.flatten) := by
  let I := liftGrammar G f
  refine Grammar.Derives.rec (G:=I)
    (motive_1:=fun a ws _ => clean (tuple edge ws)→Model G f edge φ (name G a (tuple edge ws)) (WellNestedWordProblem.MCFG.value (charges φ edge) ws.flatten))
    (motive_2:=fun ns args _ => ∀ hs:ns∈suffixes G,clean (args.map (tuple edge)).flatten →
      Model G f edge φ (seq G ⟨ns,hs⟩ (args.map (tuple edge)).flatten) (WellNestedWordProblem.MCFG.value (charges φ edge) args.flatten.flatten))
    ?_ ?_ ?_ der readable
  · intro p hp args ds ih ok
    let ts := args.map (tuple edge)
    have sizes := arg_sizes G f edge ds
    have linear := (liftWN G wn f p hp).1
    have allowed : readOK (rows edge ts p.terms) := by
      intro row hr
      apply ok
      rw [evaluation]
      exact List.mem_map.mpr ⟨row,hr,rfl⟩
    have nons := readable_subterms p ts linear sizes allowed
    have goods : ∀r∈rows edge ts p.terms,good r := by
      intro row hr s hs
      have mem := (symbol_perm p ts linear sizes (edge:=edge)).mem_iff.mp (List.mem_flatten.mpr ⟨row,hr,hs⟩)
      obtain ha|ha := List.mem_append.mp mem
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact ed _ (nons _ mem)
      · obtain ⟨xs,hxs,ht⟩ := List.mem_flatten.mp ha
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hxs
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
        exact valid_sum (w.map edge) (fun x hx => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; exact ed b) (nons _ mem)
    have len : ((terminals p.terms).map edge).length≤literalCap G := by
      have h := literal_le G (p:=onRule f p) hp
      simpa [onRule,lit_map] using h
    have H := one_fork G f edge φ (Fork.rule p hp ts sizes linear allowed goods)
      (one_leaf G f edge φ (Leaf.literals _ len))
      (ih (body_suffix G hp) (fun s hs => nons _ (List.mem_append_right _ hs)))
    rw [evaluation,WellNestedWordProblem.MCFG.terminal_contribution_formula (charges φ edge) I.arity p args linear (ds.imp (fun _ _ h => h.arity))]
    simpa [nodeValue,name,cost,pack,show charges φ edge=(fun x => φ (mark (edge x))) from rfl,WellNestedWordProblem.MCFG.value,List.map_map,Function.comp_def,ts] using H
  · intro hs _
    simpa [seq,nodeValue,WellNestedWordProblem.MCFG.value] using one_leaf G f edge φ (Leaf.empty (G:=G))
  · intro a w ns args d ds iw is hs cleanAll
    let u := tuple edge w
    let v := (args.map (tuple edge)).flatten
    have full : clean (u++v) := cleanAll
    have valid : good (u++v) := by
      intro t ht
      have member : t∈((w::args).map (tuple edge)).flatten := ht
      obtain ⟨z,hz,ht'⟩ := List.mem_flatten.mp member
      obtain ⟨ws,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht'
      exact valid_sum (w.map edge) (fun y hy => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy; exact ed b) (full _ ht)
    have lu : u.length=G.arity a := by simpa [u,tuple,I,liftGrammar] using d.arity
    have lv : v.length=(ns.map G.arity).sum := by rw [show v.length=((args.map (tuple edge)).map List.length).sum from List.length_flatten, arg_sizes G f edge ds]
    have H := one_fork G f edge φ (Fork.cons a ns hs u v lu lv valid)
      (iw (fun s h => full _ (List.mem_append_left _ h)))
      (is (tail_suffix G hs) (fun s h => full _ (List.mem_append_right _ h)))
    simpa [u,v,seq,nodeValue] using H

#print axioms forward
end WNPlane.SyllableParser
