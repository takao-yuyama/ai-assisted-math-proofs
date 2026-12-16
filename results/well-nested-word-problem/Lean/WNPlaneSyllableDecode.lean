import WNPlaneSyllableForward

/-! Decode a pumped annotated binary tree into a real tuple derivation.
The component lengths of each nonterminal determine how to split the
flattened annotation of a list of arguments. -/
namespace WNPlane.SyllableParser
open WellNestedMCFG TreeAdjoiningLanguages.HeadFiniteFibers WellNestedWordProblem.ParikhTrees
open SyllableSpans SyllableTrace SyllableRule
variable {A B N M X : Type} [AddCommMonoid M] [Finite B]
variable (G : Grammar A N) (f : B→A) (edge : B→Trace) (φ : Span→M)

theorem pack_inj {x y : List Trace} (h : pack x=pack y) : x=y :=
  List.map_injective_iff.mpr mark_injective (List.cons.inj h).2

private theorem cut {a b l r : List X} (len : a.length=b.length) (e : a++l=b++r) : a=b ∧ l=r := by
  induction a generalizing b with
  | nil => cases b with | nil => exact ⟨rfl,e⟩ | cons => simp at len
  | cons a xs ih =>
    cases b with
    | nil => simp at len
    | cons b ys =>
      obtain ⟨eq,rest⟩ := List.cons.inj e
      obtain ⟨tail,final⟩ := ih (by simpa using len) rest
      exact ⟨congrArg₂ List.cons eq tail,final⟩

private theorem segment_eq {l r : List (List X)} (dims : l.map List.length=r.map List.length)
    (same : l.flatten=r.flatten) : l=r := by
  induction l generalizing r with
  | nil => cases r with | nil => rfl | cons => contradiction
  | cons a as_ ih =>
    cases r with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨eq,t⟩ := List.cons.inj dims
      obtain ⟨v,w⟩ := cut eq same
      exact congrArg₂ List.cons v (ih t w)

def Meaning : Label G→M→Prop
  | (.inl a,s),x => ∃ws,(liftGrammar G f).Derives a ws ∧ pack (tuple edge ws)=s ∧ WellNestedWordProblem.MCFG.value (charges φ edge) ws.flatten=x
  | (.inr none,s),x => x=WellNestedWordProblem.MCFG.value φ s.tail
  | (.inr (some q),s),x => ∃args,List.Forall₂ (liftGrammar G f).Derives q.val args ∧
      pack (args.map (tuple edge)).flatten=s ∧ WellNestedWordProblem.MCFG.value (charges φ edge) args.flatten.flatten=x

private theorem leaf_meaning {q : Label G} (h : Leaf G q) : Meaning G f edge φ q (nodeValue G φ q) := by
  cases h with
  | literals => rfl
  | empty => exact ⟨[],.nil,rfl,rfl⟩

private theorem merge_meaning {q l r : Label G} {x y : M} (h : Fork G f edge q l r)
    (left : Meaning G f edge φ l x) (right : Meaning G f edge φ r y) :
    Meaning G f edge φ q (nodeValue G φ q+(x+y)) := by
  cases h with
  | rule p hp args sizes linear _ _ =>
    obtain ⟨real,der,e,weight⟩ := right
    have marks : real.map (tuple edge)=args := segment_eq ((arg_sizes G f edge der).trans sizes.symm) (pack_inj e)
    refine ⟨evalTerms real p.terms,.step p hp real der,?_,?_⟩
    · rw [evaluation,marks]
    · rw [WellNestedWordProblem.MCFG.terminal_contribution_formula (charges φ edge) G.arity p real linear (der.imp (fun _ _ h => h.arity)),weight]
      change x=WellNestedWordProblem.MCFG.value φ _ at left
      rw [left]
      simp [nodeValue,name,pack,show charges φ edge=(fun b => φ (mark (edge b))) from rfl,WellNestedWordProblem.MCFG.value,List.map_map,Function.comp_def]
  | cons a ns hs u v _ _ _ =>
    obtain ⟨ws,der,uEq,weight⟩ := left
    obtain ⟨args,ders,vEq,weights⟩ := right
    refine ⟨ws::args,.cons der ders,?_,?_⟩
    · change pack (tuple edge ws++(args.map (tuple edge)).flatten)=pack (u++v)
      rw [pack_inj uEq,pack_inj vEq]
    · simp [nodeValue,seq,weight,weights]

theorem decode {q : Label G} {x : M} (h : Model G f edge φ q x) : Meaning G f edge φ q x := by
  obtain ⟨t,good,rfl,rfl⟩ := h
  induction t with
  | leaf n a b =>
    simpa [treeWeight,WellNestedWordProblem.ParikhTrees.total,labels,tag] using leaf_meaning G f edge φ good.1
  | fork n l r il ir =>
    have e : treeWeight (nodeValue G φ) (.fork n l r)=nodeValue G φ n+(treeWeight (nodeValue G φ) l+treeWeight (nodeValue G φ) r) := by
      simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,labels]
    rw [e]
    exact merge_meaning G f edge φ good.1 (il good.2.1) (ir good.2.2)

#print axioms decode
end WNPlane.SyllableParser
