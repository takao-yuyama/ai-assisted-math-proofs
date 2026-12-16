import WNBranchCircleEquation
import WNBranchBlueInterpolation

/-! The single blue family associated with a genuine grammar hole
satisfies the circular identity simultaneously for every derivable red
tuple and every parameter value, including the identity and recovery
values. -/
namespace WellNestedWordProblem.PathCoefficients.Blue
open WellNestedMCFG WellNestedWordProblem.OrderedBranch.Circular WellNestedWordProblem.PathEquations WellNestedWordProblem.PathCoefficients.Families
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {T N G U : Type} [Group G]

def wrap (k : ℕ) (red : ℕ→G) : List ℕ→Expr G (Fin k)
  | [] => .const 1
  | j::l => .mul (.mul (.const (red j)) (if h : j<k then .var ⟨j,h⟩ else .const 1)) (wrap k red l)

theorem wrap_eval (k : ℕ) (red : ℕ→G) (x : Fin k→G) (l : List ℕ) :
    (wrap k red l).eval x=(l.map (fun i => red i*padded k x i)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih => by_cases h : j<k <;> simp [wrap,h,Expr.eval,padded,ih]

theorem red_law {Γ : Grammar T N} (wn : Γ.WellNested) (terminal : T→G)
    (unit : ∀w∈Γ.language,(w.map terminal).prod=1) (k : ℕ) {a : N} (bound : Γ.arity a≤k)
    (x : Fin k→G) (inside : x∈Closure (exteriors Γ terminal k a)) (r : Tuple T) (deriv : Γ.Derives a r) :
    ((List.range (Γ.arity a)).map (fun i => ((r.getD i []).map terminal).prod*padded k x i)).prod=1 := by
  let red (i : ℕ) := ((r.getD i []).map terminal).prod
  rw [←wrap_eval k red]
  apply inside
  rintro _ ⟨O,ctx,rfl⟩
  rw [wrap_eval]
  convert actual_circle wn terminal unit ctx r deriv using 2
  apply List.map_congr_left
  intro j hj
  have live : j<k := (List.mem_range.mp hj).trans_le bound
  simp [red,padded,live,Branch.values]

theorem parameterized_circle {Γ : Grammar T N} (wn : Γ.WellNested) (terminal : T→G)
    (unit : ∀w∈Γ.language,(w.map terminal).prod=1) (tf : WNPlane.TorsionFiniteWP)
    {ev : U→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (Good : Block G→Prop) (sel : CanSelect Good) :
    ∃k : ℕ,∃R : Set (Fin k→G),∃P : Set (Block G),R.Finite ∧ P.Finite ∧ (∀b∈P,Good b) ∧
      ∀a O,WellNestedWordProblem.OrderedBranch.Branch Γ a O → Γ.arity a≤k ∧
      ∃F : Family G (Fin k),(∃h,F.value h=Branch.values terminal k (exterior O)) ∧
        F.value F.params.origin∈R ∧ F.variablePool⊆P ∧
        ∀h r,Γ.Derives a r →
        ((List.range (Γ.arity a)).map (fun i => ((r.getD i []).map terminal).prod*padded k (F.value h) i)).prod=1 := by
  obtain ⟨k,R,P,rf,pf,good,run⟩ := interpolate wn terminal unit tf m wp Good sel
  refine ⟨k,R,P,rf,pf,good,?_⟩
  intro a O ctx
  obtain ⟨depth,F,sound,real,base,vars⟩ := run a O ctx
  exact ⟨depth,F,real,base,vars,fun h _ d => red_law wn terminal unit k depth _ (sound h) _ d⟩

#print axioms red_law
#print axioms parameterized_circle
end WellNestedWordProblem.PathCoefficients.Blue
