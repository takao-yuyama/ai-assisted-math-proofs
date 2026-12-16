import WNExchangeMixed

/-! The exact lower-degree polynomials occurring at the sign changes
of the comparison word, with the first and last selected occurrences kept separate. -/
namespace WellNestedWordProblem.Exchange.Switches
open WellNestedWordProblem.Exchange.Mixed
variable {G : Type} [Group G]

def slots (left right : G) (mid : List (G × Bool)) : List (Symbol G) :=
  mid.flatMap (fun q => childWord 1 left right q.1 q.2 true)

theorem slots_degree (l r : G) (mid : List (G × Bool)) : degree (slots l r mid) = mid.length := by
  induction mid with
  | nil => rfl
  | cons a mid ih => simp [slots,child_degree] at ih ⊢; omega

theorem slots_read (l r t : G) (mid : List (G × Bool)) :
    read t (slots l r mid) = (mid.map (fun q => conjugate q.1 (signed q.2 (l*t*r)))).prod := by
  induction mid with
  | nil => rfl
  | cons a mid ih =>
    rw [show slots l r (a::mid) = childWord 1 l r a.1 a.2 true ++ slots l r mid by rfl]
    rw [show ∀ u v : List (Symbol G), read t (u++v) = read t u * read t v by intro u v; simp [WellNestedWordProblem.Exchange.Mixed.read],
      child_read,ih]
    rfl

omit [Group G] in
private theorem degree_const (c : G) : degree [.const c] = 0 := rfl
omit [Group G] in
private theorem degree_var (b : Bool) : degree [.var (G:=G) b] = 1 := rfl

def gap (first : Bool) (fixed h c c' : G) (mid : List (G × Bool)) : List (Symbol G) :=
  if first then
    [.const (fixed*c⁻¹)] ++ slots 1 (h*fixed) mid ++ [.const (c'*fixed⁻¹)]
  else [.const (fixed⁻¹*c⁻¹)] ++ slots (fixed*h) 1 mid ++ [.const (c'*fixed)]

theorem gap_degree (first : Bool) (fixed h c c' : G) (mid : List (G × Bool)) :
    degree (gap first fixed h c c' mid) = mid.length := by
  cases first <;> simp only [gap,Bool.false_eq_true,ite_false,ite_true,degree_append,slots_degree,degree_const,Nat.zero_add,Nat.add_zero]

theorem gap_read (first : Bool) (u h v c c' : G) (mid : List (G × Bool)) :
    read (if first then u else v) (gap first (if first then v else u) h c c' mid) =
      connector u h v c c' first (!first) mid := by
  have app (t : G) (a b : List (Symbol G)) : read t (a++b) = read t a*read t b := by simp [WellNestedWordProblem.Exchange.Mixed.read]
  cases first <;> simp only [gap,↓reduceIte,Bool.false_eq_true,Bool.not_false,Bool.not_true,app,slots_read] <;>
    simp [connector,constants,leftPart,rightPart,WellNestedWordProblem.Exchange.Mixed.read,atom,mul_assoc]

/-- In a nonempty interior gap from plus to minus, the varying letter is on
the left of h v. Its adjacent switch coefficients are D or (h v) D (h v)⁻¹. -/
theorem inner_plus (h v c c' : G) (b : Bool) :
    connector 1 1 (h*v) c c' b (!b) [] =
      (if b then conjugate (h*v) (c⁻¹*c') else c⁻¹*c') := by
  rw [immediate_switch]
  cases b <;> simp [rightPart,conjugate,mul_assoc]

/-- In a gap from minus to plus, the varying letter is on the right of u h. -/
theorem inner_minus (u h c c' : G) (b : Bool) :
    connector (u*h) 1 1 c c' b (!b) [] =
      (if b then c⁻¹*c' else conjugate (u*h)⁻¹ (c⁻¹*c')) := by
  rw [immediate_switch]
  cases b <;> simp [rightPart,conjugate,mul_assoc]

def central (h u v c : G) (first : Bool) (mid : List (G × Bool)) :=
  v * constants u h v mid * c * leftPart first u v

def centralWord (h v c : G) (first : Bool) (mid : List (G × Bool)) : List (Symbol G) :=
  [.const v] ++ slots 1 (h*v) mid ++ [.const c] ++ (if first then [.var true] else [.const v⁻¹])

theorem central_degree (h v c : G) (first : Bool) (mid : List (G × Bool)) :
    degree (centralWord h v c first mid) = mid.length + if first then 1 else 0 := by
  cases first <;> simp only [centralWord,Bool.false_eq_true,ite_false,ite_true,degree_append,slots_degree,degree_const,degree_var,Nat.zero_add,Nat.add_zero]

theorem central_read (h u v c : G) (first : Bool) (mid : List (G × Bool)) :
    read u (centralWord h v c first mid) = central h u v c first mid := by
  have app (a b : List (Symbol G)) : read u (a++b) = read u a*read u b := by simp [WellNestedWordProblem.Exchange.Mixed.read]
  cases first <;> simp only [centralWord,↓reduceIte,Bool.false_eq_true,app,slots_read] <;>
    simp [central,constants,leftPart,WellNestedWordProblem.Exchange.Mixed.read,atom,signed,mul_assoc]

/-- Central exceptional case: no intermediate occurrence and first chosen
sign negative. The central prefix is a quadratic conjugation in v. -/
theorem central_empty_negative (h u v c : G) :
    central h u v c false [] = conjugate v c := by simp [central,constants,leftPart,conjugate]

#print axioms gap_read
#print axioms central_read
#print axioms inner_minus
end WellNestedWordProblem.Exchange.Switches
