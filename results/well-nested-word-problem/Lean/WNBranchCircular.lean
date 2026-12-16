import WNOrderedBranch

/-! Circular gaps of a one-hole context. The prefix before the first
hole is appended to the final gap. Moving an initial terminal word across
the cut has no effect on any circular gap, including at arity one. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
variable {A B I : Type}

structure Cut (A I : Type) where
  front : List A
  afters : List (I×List A)
  deriving DecidableEq

def parse : List (A⊕I)→Cut A I
  | [] => ⟨[],[]⟩
  | .inl t::w => let z := parse w; ⟨t::z.front,z.afters⟩
  | .inr i::w => let z := parse w; ⟨[],(i,z.front)::z.afters⟩

def trailing (x : List A) : List (I×List A)→List (I×List A)
  | [] => []
  | [p] => [(p.1,p.2++x)]
  | p::q::l => p::trailing x (q::l)

def circle (w : List (A⊕I)) := trailing (parse w).front (parse w).afters

theorem trailing_empty (l : List (I×List A)) : trailing [] l=l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => simp [trailing]
    | cons q l => exact congrArg (p::·) ih

theorem trailing_append (a b : List A) (l : List (I×List A)) :
    trailing a (trailing b l)=trailing (b++a) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => simp [trailing,List.append_assoc]
    | cons q l =>
      cases l with
      | nil => simp [trailing,List.append_assoc]
      | cons s l => exact congrArg (p::·) ih

theorem keys (w : List (A⊕I)) : (parse w).afters.map Prod.fst=w.filterMap Sum.getRight? := by
  induction w with
  | nil => rfl
  | cons t w ih => cases t with
    | inl a => exact ih
    | inr i => exact congrArg (i::·) ih

theorem trailing_keys (a : List A) (l : List (I×List A)) : (trailing a l).map Prod.fst=l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p l ih => cases l with
    | nil => rfl
    | cons q l => exact congrArg (p.1::·) ih

theorem circle_keys (w : List (A⊕I)) : (circle w).map Prod.fst=w.filterMap Sum.getRight? :=
  (trailing_keys _ _).trans (keys w)

theorem parse_left (p : List A) (w : List (A⊕I)) :
    parse (p.map Sum.inl++w)=⟨p++(parse w).front,(parse w).afters⟩ := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.map_cons,List.cons_append,parse,ih]

private theorem parse_right (w : List (A⊕I)) (p : List A) :
    parse (w++p.map Sum.inl)=
      if (parse w).afters=[] then ⟨(parse w).front++p,[]⟩ else ⟨(parse w).front,trailing p (parse w).afters⟩ := by
  classical
  induction w with
  | nil => simpa [parse] using parse_left p ([] : List (A⊕I))
  | cons s w ih =>
    cases s with
    | inl a => by_cases h : (parse w).afters=[] <;> simp [parse,ih,h]
    | inr i =>
      cases h : (parse w).afters with
      | nil => simp [parse,ih,h,trailing]
      | cons q l => simp [parse,ih,h,trailing]

theorem rotate_terminal_prefix (p : List A) (w : List (A⊕I)) :
    circle (p.map Sum.inl++w)=circle (w++p.map Sum.inl) := by
  classical
  unfold circle
  rw [parse_left,parse_right]
  split
  next eq => simp [eq,trailing]
  next => exact (trailing_append _ _ _).symm

#print axioms circle_keys
#print axioms rotate_terminal_prefix
end WellNestedWordProblem.OrderedBranch.Circular
