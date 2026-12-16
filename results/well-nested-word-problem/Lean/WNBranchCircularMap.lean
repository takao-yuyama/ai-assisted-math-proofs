import WNBranchCircular

/-! Reading a terminal by a word commutes with taking circular gaps.
The word of all letters in the gaps differs from the original terminal
projection by a cyclic permutation whenever at least one hole occurs. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
variable {A B I : Type}

def readSymbol (f : A→List B) : A⊕I→List (B⊕I)
  | .inl x => (f x).map .inl
  | .inr j => [.inr j]

def readPair (f : A→List B) (p : I×List A) : I×List B := (p.1,p.2.flatMap f)

theorem parse_read (f : A→List B) (w : List (A⊕I)) :
    parse (w.flatMap (readSymbol f))=⟨(parse w).front.flatMap f,(parse w).afters.map (readPair f)⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | inl x => simp only [List.flatMap_cons,readSymbol,parse_left,ih,parse]
    | inr j => simp only [List.flatMap_cons,readSymbol,List.singleton_append,parse,ih,List.map_cons,readPair,List.flatMap_nil]

theorem trailing_read (f : A→List B) (x : List A) (l : List (I×List A)) :
    trailing (x.flatMap f) (l.map (readPair f))=(trailing x l).map (readPair f) := by
  induction l with
  | nil => rfl
  | cons p l ih => cases l with
    | nil => simp [trailing,readPair]
    | cons q l => exact congrArg (readPair f p::·) ih

theorem circle_read (f : A→List B) (w : List (A⊕I)) :
    circle (w.flatMap (readSymbol f))=(circle w).map (readPair f) := by
  unfold circle; rw [parse_read]; apply trailing_read

theorem parse_material (w : List (A⊕I)) : (parse w).front++(parse w).afters.flatMap Prod.snd=w.filterMap Sum.getLeft? := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | inl x => exact congrArg (x::·) ih
    | inr j => exact ih

theorem trailing_material (x : List A) {l : List (I×List A)} (ne : l≠[]) :
    (trailing x l).flatMap Prod.snd=l.flatMap Prod.snd++x := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons p l ih => cases l with
    | nil => simp [trailing]
    | cons q l => simp only [trailing,List.flatMap_cons,List.append_assoc,ih (by simp)]

theorem circle_material {w : List (A⊕I)} (nonempty : (parse w).afters≠[]) :
    ((circle w).flatMap Prod.snd).Perm (w.filterMap Sum.getLeft?) := by
  rw [←parse_material,show (circle w).flatMap Prod.snd=_ from trailing_material (parse w).front nonempty]
  exact List.perm_append_comm

#print axioms circle_read
#print axioms circle_material
end WellNestedWordProblem.OrderedBranch.Circular
