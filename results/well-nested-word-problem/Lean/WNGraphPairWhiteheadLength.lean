import WNGraphPairWhiteheadMoves
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E:Type} [DecidableEq E] (s:Direction E→Bool) (a:Direction E)

def bridge (u v:Direction E) : List (Direction E) :=
  match s (opposite u),s v with
  | false,true => [a]
  | true,false => [opposite a]
  | _,_ => []

omit [DecidableEq E] in
theorem bridge_value (u v:Direction E) : eval (bridge s a u v)=
    (contribution s (letter a) (opposite u))⁻¹*contribution s (letter a) v := by
  cases l:s (opposite u) <;> cases r:s v <;> simp [eval,bridge,contribution,l,r]

def cut (u v:Direction E) : ℕ := if s (opposite u)=s v then 0 else 1

omit [DecidableEq E] in
theorem bridge_size (u v:Direction E) : (bridge s a u v).length=cut s u v := by
  cases l:s (opposite u) <;> cases r:s v <;> simp [cut,bridge,l,r]

def between (first prev:Direction E) : List (Direction E)→List (Direction E)
  | [] => bridge s a prev first
  | d::ds => bridge s a prev d ++ middle a d ++ between first d ds

def turns (first prev:Direction E) : List (Direction E)→ℕ
  | [] => cut s prev first
  | d::ds => cut s prev d + turns first d ds

def multiplicity : List (Direction E)→ℕ
  | [] => 0
  | d::ds => (if d.1=a.1 then 1 else 0) + multiplicity ds

def cycled : List (Direction E)→List (Direction E)
  | [] => []
  | d::ds => middle a d ++ between s a d d ds

def changes : List (Direction E)→ℕ
  | [] => 0
  | d::ds => turns s d d ds

omit [DecidableEq E] in
@[simp] theorem eval_append (u v:List (Direction E)) : eval (u++v)=eval u*eval v := by simp [eval]
omit [DecidableEq E] in
@[simp] theorem eval_cons (d:Direction E) (v:List (Direction E)) : eval (d::v)=letter d*eval v := rfl

theorem between_value (yes:s a=true) (no:s (opposite a)=false) (first prev:Direction E) (w:List (Direction E)) :
    eval (between s a first prev w)=(contribution s (letter a) (opposite prev))⁻¹*
      automorphism s a (eval w)*contribution s (letter a) first := by
  induction w generalizing prev with
  | nil => simpa only [between,show eval ([]:List (Direction E))=1 by rfl,map_one,mul_one] using bridge_value s a prev first
  | cons d ds ih =>
    simp only [between,eval_append,bridge_value,eval_cons,map_mul,factored s a yes no,ih]
    group

theorem cycled_value (yes:s a=true) (no:s (opposite a)=false) (w:List (Direction E)) :
    ∃g:FreeGroup E,eval (cycled s a w)=g⁻¹*automorphism s a (eval w)*g := by
  cases w with
  | nil => exact ⟨1,by simp [cycled,eval]⟩
  | cons d ds =>
    refine ⟨contribution s (letter a) d,?_⟩
    simp only [cycled,eval_append,eval_cons,map_mul,between_value s a yes no,factored s a yes no]
    group

theorem middle_size (d:Direction E) : (middle a d).length+(if d.1=a.1 then 1 else 0)=1 := by
  by_cases h:d.1=a.1 <;> simp [middle,h]

theorem between_size (first prev:Direction E) (w:List (Direction E)) :
    (between s a first prev w).length+multiplicity a w=w.length+turns s first prev w := by
  induction w generalizing prev with
  | nil => simp [between,bridge_size,multiplicity,turns]
  | cons d ds ih =>
    simp only [between,List.length_append,bridge_size,multiplicity,List.length_cons,turns]
    have := middle_size a d
    have := ih d
    omega

/-- A representative conjugate to the Whitehead image has the exact
unreduced length correction, including the last-to-first turn. -/
theorem cyclic_length (w:List (Direction E)) :
    (cycled s a w).length+multiplicity a w=w.length+changes s w := by
  cases w with
  | nil => rfl
  | cons d ds =>
    simp only [cycled,changes,List.length_append,multiplicity,List.length_cons]
    have := middle_size a d
    have := between_size s a d d ds
    omega

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.cyclic_length
#print axioms WellNestedWordProblem.GraphPair.Whitehead.cycled_value
