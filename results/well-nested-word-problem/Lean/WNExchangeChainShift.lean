import WNExchangeChain

/-! Moving the two frozen ends of a changed cell into a normalized equation.
At sign changes this only conjugates an actual former switch coefficient. -/
namespace WellNestedWordProblem.Exchange.ChainShift
open WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Mixed
variable {G : Type} [Group G]

def moved (a b : G) : Chain G → Branch G
  | .end_ s => ⟨leftPart s a b,.end_ s,rightPart s a b⟩
  | .step s c t => let rest := moved a b t
                   ⟨leftPart s a b,.step s (rightPart s a b*c*rest.left) rest.body,rest.right⟩

@[simp] theorem left (a b : G) (t : Chain G) : (moved a b t).left=leftPart (first t) a b := by cases t <;> rfl
@[simp] theorem shape (a b : G) (t : Chain G) : first (moved a b t).body=first t := by cases t <;> rfl
@[simp] theorem arity_moved (a b : G) (t : Chain G) : arity (moved a b t).body=arity t := by
  induction t with
  | end_ => rfl
  | step s c t ih => exact congrArg (·+1) ih

theorem evaluated (a b x : G) (t : Chain G) : (moved a b t).run x = run (a*x*b) t := by
  induction t with
  | end_ s => exact (sandwich s x a b).symm
  | step s c t ih =>
    simp only [moved,Branch.run,run] at ⊢ ih
    rw [sandwich s x a b,←ih]
    simp [mul_assoc]

def source (a b : G) (s : Bool) (c : G) := if s then conjugate b c else conjugate a⁻¹ c

def tagged : Chain G → List (Bool × G)
  | .end_ _ => []
  | .step s c t => (if s=first t then [] else [(s,c)]) ++ tagged t

omit [Group G] in
theorem values (t : Chain G) : (tagged t).map Prod.snd = switches t := by
  induction t with
  | end_ => rfl
  | step s c t ih => by_cases e : s=first t <;> simp [tagged,switches,junction,e,ih]

theorem all_switches (a b : G) (t : Chain G) :
    switches (moved a b t).body = (tagged t).map (fun (s,c) => source a b s c) := by
  induction t with
  | end_ => rfl
  | step s c t ih =>
    simp only [moved,switches,shape,left,tagged,List.map_append,ih]
    cases s <;> cases first t <;> simp [junction,source,leftPart,rightPart,conjugate]

#print axioms all_switches
#print axioms evaluated
end WellNestedWordProblem.Exchange.ChainShift
