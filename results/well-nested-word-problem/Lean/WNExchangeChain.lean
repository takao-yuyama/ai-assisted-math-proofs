import WNExchangeMixed

/-! All sign-changing coefficients of a comparison between two nonempty
branches, including the central junction and the inverse-order half. -/
namespace WellNestedWordProblem.Exchange.Chain
open WellNestedWordProblem.Exchange.Mixed (signed)
variable {G : Type} [Group G]

inductive Chain (G : Type) where
  | end_ (sign : Bool)
  | step (sign : Bool) (coefficient : G) (tail : Chain G)

def first : Chain G → Bool | .end_ b | .step b _ _ => b
def last : Chain G → Bool | .end_ b => b | .step _ _ t => last t
def arity : Chain G → Nat | .end_ _ => 1 | .step _ _ t => arity t + 1

def junction (a b : Bool) (c : G) : List G := if a=b then [] else [c]
def switches : Chain G → List G
  | .end_ _ => []
  | .step b c t => junction b (first t) c ++ switches t

def run (x : G) : Chain G → G
  | .end_ b => signed b x
  | .step b c t => signed b x * c * run x t

def glue : Chain G → G → Chain G → Chain G
  | .end_ s, c, v => .step s c v
  | .step s a t, c, v => .step s a (glue t c v)

def invert : Chain G → Chain G
  | .end_ b => .end_ (!b)
  | .step b c t => glue (invert t) c⁻¹ (.end_ (!b))

omit [Group G] in
@[simp] theorem first_glue (u v : Chain G) (c : G) : first (glue u c v) = first u := by cases u <;> rfl
omit [Group G] in
@[simp] theorem last_glue (u v : Chain G) (c : G) : last (glue u c v) = last v := by induction u <;> simp [glue,last, *]
omit [Group G] in
@[simp] theorem arity_glue (u v : Chain G) (c : G) : arity (glue u c v) = arity u+arity v := by
  induction u <;> simp [glue,arity, *] <;> omega
omit [Group G] in
theorem switches_glue (u v : Chain G) (c : G) :
    switches (glue u c v) = switches u ++ junction (last u) (first v) c ++ switches v := by
  induction u <;> simp [glue,switches,last,List.append_assoc, *]

theorem run_glue (x : G) (u v : Chain G) (c : G) : run x (glue u c v) = run x u * c * run x v := by
  induction u <;> simp [glue,run, *,mul_assoc]

@[simp] theorem first_invert (t : Chain G) : first (invert t) = !(last t) := by
  induction t with
  | end_ b => rfl
  | step b c t ih => rw [invert,first_glue,ih]; rfl
@[simp] theorem last_invert (t : Chain G) : last (invert t) = !(first t) := by cases t <;> simp [invert,first,last]
@[simp] theorem arity_invert (t : Chain G) : arity (invert t) = arity t := by induction t <;> simp [invert,arity, *]

theorem switches_invert (t : Chain G) : switches (invert t) = (switches t).reverse.map (·⁻¹) := by
  induction t with
  | end_ s => rfl
  | step b c t ih =>
    rw [invert,switches_glue,last_invert,ih]
    change _ ++ junction (!(first t)) (!b) c⁻¹ ++ [] = ((junction b (first t) c ++ switches t).reverse).map (·⁻¹)
    cases b <;> cases first t <;> simp [junction]

theorem run_invert (x : G) (t : Chain G) : run x (invert t) = (run x t)⁻¹ := by
  induction t with
  | end_ b => cases b <;> simp [invert,run,signed]
  | step b c t ih => rw [invert,run_glue,ih]; cases b <;> simp [run,signed,mul_assoc]

structure Branch (G : Type) where
  left : G
  body : Chain G
  right : G

def Branch.run (a : Branch G) (x : G) := a.left * WellNestedWordProblem.Exchange.Chain.run x a.body * a.right

def compare (a b : Branch G) : Chain G := glue (invert b.body) (b.left⁻¹*a.left) a.body

theorem comparison_switches (a b : Branch G) (same : first a.body=first b.body) :
    switches (compare a b) = (switches b.body).reverse.map (·⁻¹) ++ [b.left⁻¹*a.left] ++ switches a.body := by
  rw [compare,switches_glue,switches_invert,last_invert,same]
  cases first b.body <;> simp [junction]

theorem comparison_arity (a b : Branch G) (size : arity b.body=arity a.body) :
    arity (compare a b)=2*arity a.body := by simp [compare,size,Nat.two_mul]

theorem comparison_run (a b : Branch G) (x : G) :
    a.run x = b.run x ↔ run x (compare a b) = b.right * a.right⁻¹ := by
  rw [compare,run_glue,run_invert]
  change a.left * run x a.body * a.right = b.left * run x b.body * b.right ↔ _
  constructor
  · intro eq
    have m := congrArg (fun z : G => (run x b.body)⁻¹*b.left⁻¹*z*a.right⁻¹) eq
    simpa [mul_assoc] using m
  · intro eq
    have m := congrArg (fun z : G => b.left*run x b.body*z*a.right) eq
    simpa [mul_assoc] using m

#print axioms comparison_switches
#print axioms comparison_run
end WellNestedWordProblem.Exchange.Chain
