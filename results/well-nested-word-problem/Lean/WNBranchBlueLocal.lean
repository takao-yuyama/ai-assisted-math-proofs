import WNBranchCircularMap
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Replacing an unmarked interval by material of the same group value
preserves every circular gap. A wrapping interval uses the product of
the suffix followed by the prefix, in that order. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
variable {G I : Type} [Group G]

def valPair (p : I×List G) : I×G := (p.1,p.2.prod)
def cutValue (w : List (G⊕I)) : G×List (I×G) := ((parse w).front.prod,(parse w).afters.map valPair)
def circleValue (w : List (G⊕I)) := (circle w).map valPair

private def finish (x : G) : List (I×G)→List (I×G)
  | [] => []
  | [p] => [(p.1,p.2*x)]
  | p::q::l => p::finish x (q::l)

private theorem finish_map (x : List G) (l : List (I×List G)) :
    (trailing x l).map valPair=finish x.prod (l.map valPair) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => simp [trailing,finish,valPair,List.prod_append]
    | cons q l => exact congrArg (valPair p::·) ih

private theorem prepend_same {w v : List (G⊕I)} (p : List (G⊕I)) (eq : cutValue w=cutValue v) :
    cutValue (p++w)=cutValue (p++v) := by
  induction p with
  | nil => exact eq
  | cons a p ih =>
    have front := congrArg Prod.fst ih
    have other := congrArg Prod.snd ih
    change (parse (p++w)).front.prod=(parse (p++v)).front.prod at front
    change (parse (p++w)).afters.map valPair=(parse (p++v)).afters.map valPair at other
    cases a with
    | inl t => exact Prod.ext (congrArg (t*·) front) other
    | inr j =>
      unfold cutValue
      simp only [List.cons_append,parse,List.map_cons,valPair]
      rw [front,other]

theorem equal_middle (l r : List (G⊕I)) (p q : List G) (eq : p.prod=q.prod) :
    circleValue (l++(p.map Sum.inl++r))=circleValue (l++(q.map Sum.inl++r)) := by
  have h : cutValue (p.map Sum.inl++r)=cutValue (q.map Sum.inl++r) := by
    simp only [cutValue,parse_left,List.prod_append,eq]
  have c := prepend_same l h
  have applyFinish (w : List (G⊕I)) : circleValue w=finish (cutValue w).1 (cutValue w).2 :=
    finish_map _ _
  rw [applyFinish,applyFinish,c]

theorem equal_ends (w : List (G⊕I)) (l r l' r' : List G) (eq : r.prod*l.prod=r'.prod*l'.prod) :
    circleValue (l.map Sum.inl++(w++r.map Sum.inl))=circleValue (l'.map Sum.inl++(w++r'.map Sum.inl)) := by
  have rotate (a b : List G) : circleValue (a.map Sum.inl++(w++b.map Sum.inl))=
      circleValue (w++(b++a).map Sum.inl) := by
    unfold circleValue
    rw [rotate_terminal_prefix,List.append_assoc,List.map_append]
  rw [rotate,rotate]
  simpa using equal_middle w ([] : List (G⊕I)) (r++l) (r'++l') (by simpa using eq)

theorem read_compact (w : List ((List G)⊕I)) :
    circleValue (w.flatMap (readSymbol id))=circleValue (w.map (Sum.map List.prod id)) := by
  have eq : w.map (Sum.map List.prod id)=w.flatMap (readSymbol (fun x => [x.prod])) := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a <;> exact congrArg (_::·) ih
  rw [eq]
  simp only [circleValue,circle_read,List.map_map]
  apply List.map_congr_left
  intro p _
  simp [Function.comp_def,readPair,valPair,List.flatMap_def]

#print axioms equal_middle
#print axioms equal_ends
#print axioms read_compact
end WellNestedWordProblem.OrderedBranch.Circular
