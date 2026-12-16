import WNBranchGraph
import WNPathWitness

/-! Simultaneous substitution of an interpolated branch and a tuple
in the equational closure of the actual child yields. The conclusion
quantifies over every group equation with arbitrary constants. -/
namespace WellNestedWordProblem.PathCoefficients.Branch
open WellNestedMCFG WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations
variable {T N G I K : Type} [Group G]

def rowExpr (xs : I→Expr G K) : (l : List I) → (Fin (l.length+1)→Expr G K) → Expr G K
  | [],b => b 0
  | i::l,b => .mul (.mul (b 0) (xs i)) (rowExpr xs l (fun j => b j.succ))

theorem rowExpr_eval (xs : I→Expr G K) (l : List I) (b : Fin (l.length+1)→Expr G K) (z : K→G) :
    (rowExpr xs l b).eval z=(tab l (fun j => (b j).eval z)).raw.value (fun i => (xs i).eval z) := by
  induction l with
  | nil => rfl
  | cons i l ih => change _*_*_= _*_*_; rw [ih]

def substituteExpr (s : Shape I) (i : I) : Expr G (Gaps s.slots⊕I) :=
  rowExpr (fun j => .var (.inr j)) (s.slots i) (fun n => .var (.inl ⟨i,n⟩))

theorem substituteExpr_eval (s : Shape I) (a : Gaps s.slots→G) (x : I→G) (i : I) :
    (substituteExpr s i).eval (Sum.elim a x)=((Linear.fromTuple s a).row i).value x := by
  unfold substituteExpr
  rw [rowExpr_eval]
  rfl

def yields (Γ : Grammar T N) (ev : T→G) (k : ℕ) (v : N) : Set (Fin k→G) :=
  {x | ∃w : Tuple T,Γ.Derives v w ∧ values ev k w=x}

theorem red_closure {Γ : Grammar T N} (wn : Γ.WellNested) (ev : T→G) (k : ℕ)
    (bound : ∀v : Vertex Γ,Γ.arity v.val≤k) (u v : Vertex Γ) (s : Shape (Fin k))
    {a : Gaps s.slots→G} {x : Fin k→G}
    (coeff : a∈Closure (Graph.coeffPaths (source Γ) (target Γ) (label wn ev k) u v s))
    (red : x∈Closure (yields Γ ev k v.val)) :
    (fun i => ((Linear.fromTuple s a).row i).value x)∈Closure (yields Γ ev k u.val) := by
  simpa only [substituteExpr_eval] using
    (binary_closure (substituteExpr s) (fun c pc y py => by
      obtain ⟨w,ok,rfl⟩ := py
      obtain ⟨z,good,rz⟩ := path_lifts wn ev k bound pc w ok
      exact ⟨z,good,funext (fun i => (rz i).symm.trans (substituteExpr_eval s c (values ev k w) i).symm)⟩)
      coeff red : (fun i => (substituteExpr s i).eval (Sum.elim a x))∈Closure (yields Γ ev k u.val))

#print axioms red_closure
end WellNestedWordProblem.PathCoefficients.Branch
