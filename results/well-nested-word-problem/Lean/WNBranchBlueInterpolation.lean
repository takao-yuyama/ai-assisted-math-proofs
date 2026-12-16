import WNBranchBlueGraph
import WNBranchInterpolation

/-! A single finite collection of baseline blue tuples and a finite pool of
parameter groups work simultaneously for every hole in every successful
derivation. The family preserves the full equations of the actual exteriors. -/
namespace WellNestedWordProblem.PathCoefficients.Blue
open WellNestedMCFG WellNestedWordProblem.OrderedBranch.Circular WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathCoefficients.Families
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G I N T U : Type} [Group G]

def applyTuple (v : I→G) (a : Linear G I) (i : I) := (a.row i).value v

def expression (v : I→G) (s : Shape I) (i : I) : Expr G (Gaps s.slots) :=
  Branch.rowExpr (fun j => .const (v j)) (s.slots i) (fun n => .var ⟨i,n⟩)

theorem expression_eval (v : I→G) (s : Shape I) (a : Gaps s.slots→G) (i : I) :
    (expression v s i).eval a=applyTuple v (Linear.fromTuple s a) i := by
  unfold expression; rw [Branch.rowExpr_eval]; rfl

def family (v : I→G) (s : Shape I) (F : Family G (Gaps s.slots)) : Family G I where
  params := F.params
  value h := applyTuple v (Linear.fromTuple s (F.value h))
  polynomial i := by
    have h := eval_mem F.params.coord F.polynomial (expression v s i)
    simpa only [expression_eval] using h

def exteriors (Γ : Grammar T N) (ev : T→G) (k : ℕ) (n : N) : Set (Fin k→G) :=
  {b | ∃O,WellNestedWordProblem.OrderedBranch.Branch Γ n O ∧ Branch.values ev k (exterior O)=b}

theorem interpolate {Γ : Grammar T N} (wn : Γ.WellNested) (terminal : T→G)
    (unit : ∀w∈Γ.language,(w.map terminal).prod=1) (tf : WNPlane.TorsionFiniteWP)
    {ev : U→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (Good : Block G→Prop) (select_ : CanSelect Good) :
    ∃k : ℕ,∃R : Set (Fin k→G),∃P : Set (Block G),R.Finite ∧ P.Finite ∧ (∀b∈P,Good b) ∧
      ∀n O,WellNestedWordProblem.OrderedBranch.Branch Γ n O → Γ.arity n≤k ∧
      ∃F : Family G (Fin k),(∀h,F.value h∈Closure (exteriors Γ terminal k n)) ∧
        (∃h,F.value h=Branch.values terminal k (exterior O)) ∧ F.value F.params.origin∈R ∧ F.variablePool⊆P := by
  classical
  obtain ⟨k,bound⟩ := Branch.arity_bound Γ
  obtain ⟨d,good,all⟩ := graph_interpolation (Branch.target Γ) (Branch.source Γ) (label Γ terminal k)
    tf m wp Good select_
  let x := rootValue Γ terminal k
  refine ⟨k,applyTuple x '' d.refs,d.pool,d.finiteRefs.image _,d.finitePool,good,?_⟩
  intro n O ctx
  obtain ⟨v,a,name,path,eq⟩ := represents wn terminal unit k bound ctx
  have depth : Γ.arity n≤k := name ▸ bound v
  obtain ⟨s,y,id,F,closed,⟨h,real⟩,base,blocks⟩ := all _ _ _ path
  refine ⟨depth,family x s F,?_,⟨h,?_⟩,⟨_,base,rfl⟩,blocks⟩
  · intro z
    have sound (b : Gaps s.slots→G) (past : b∈Graph.coeffPaths (Branch.target Γ) (Branch.source Γ)
        (label Γ terminal k) v (origin Γ) s) : applyTuple x (Linear.fromTuple s b)∈exteriors Γ terminal k n := by
      obtain ⟨P,inside,step⟩ := path_realizes wn terminal k bound past (WellNestedWordProblem.OrderedBranch.Branch.start (G:=Γ))
      exact ⟨P,name ▸ inside,(funext step).symm⟩
    simpa only [family,expression_eval] using map_closure (expression x s)
      (fun b hb => by simpa only [expression_eval] using sound b hb) (closed z)
  · change applyTuple x (Linear.fromTuple s (F.value h))=_
    rw [real,id]
    exact funext eq

#print axioms interpolate
end WellNestedWordProblem.PathCoefficients.Blue
