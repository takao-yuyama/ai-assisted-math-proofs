import WNPlaneMarkedSkeleton
import WNTwoRowRuleSemantics
import WNBranchBlueInterpolation

namespace WNPlane.MarkedTemplate
open WellNestedMCFG WellNestedWordProblem.OrderedBranch WellNestedWordProblem.OrderedBranch.TwoRows WellNestedWordProblem.PathCoefficients WellNestedWordProblem.PathEquations
variable {T G:Type} [Group G]

def rawSlot : Atom T→Option ℕ
  | .inl (.inr j) => some j
  | _ => none

def fillBlue (b:Tuple T) (l:List (Atom T)) : List (T⊕ℕ) :=
  l.flatMap (Sum.elim (fun q => [q]) (fun i => (b.getD i []).map Sum.inl))

theorem fill_slots (b:Tuple T) (l:List (Atom T)) : (fillBlue b l).filterMap Sum.getRight?=l.filterMap rawSlot := by
  induction l with
  | nil => rfl
  | cons q l ih => cases q with
    | inl q => cases q with
      | inl t => exact ih
      | inr j => exact congrArg (j::·) ih
    | inr i => simpa [fillBlue,List.filterMap_map,Function.comp_def,Sum.getRight?,rawSlot,List.filterMap_cons] using ih

def groupValue (terminal:T→G) (r b:Tuple T) (l:List (Atom T)) :=
  ((l.flatMap (readAt r b)).map terminal).prod

theorem fill_value (terminal:T→G) (r b:Tuple T) (l:List (Atom T)) :
    val terminal (fillBlue b l) r=groupValue terminal r b l := by
  unfold val fillBlue groupValue
  rw [List.flatMap_assoc]
  apply congrArg (fun y:List T => (y.map terminal).prod)
  apply List.flatMap_congr
  intro q _
  cases q with
  | inl q => simp [readAt]
  | inr i => simp [readAt,List.flatMap_map,Contexts.block,Function.comp_def]

def slotExpr {I:Type} (inj:Fin k→I) (n:ℕ) : Expr G I := if h:n<k then .var (inj ⟨n,h⟩) else .const 1
def expr (terminal:T→G) (kr kb:ℕ) : List (Atom T)→Expr G (Fin kr⊕Fin kb)
  | [] => .const 1
  | .inl (.inl t)::l => .mul (.const (terminal t)) (expr terminal kr kb l)
  | .inl (.inr i)::l => .mul (slotExpr Sum.inl i) (expr terminal kr kb l)
  | .inr i::l => .mul (slotExpr Sum.inr i) (expr terminal kr kb l)

theorem expr_eval (terminal:T→G) (kr kb:ℕ) (r b:Tuple T) (hr:r.length≤kr) (hb:b.length≤kb)
    (l:List (Atom T)) :
    (expr terminal kr kb l).eval (Sum.elim (Branch.values terminal kr r) (Branch.values terminal kb b))=
      groupValue terminal r b l := by
  have readSlot {I:Type} (k:ℕ) (w:Tuple T) (size:w.length≤k) (j:ℕ) (inj:Fin k→I)
      (z:I→G) (same:∀i,z (inj i)=Branch.values terminal k w i) :
      (slotExpr inj j).eval z=((w.getD j []).map terminal).prod := by
    by_cases h:j<k
    · simp [slotExpr,h,Expr.eval,same,Branch.values]
    · have out:w.length≤j := by omega
      simp [slotExpr,h,Expr.eval,List.getD_eq_getElem?_getD,List.getElem?_eq_none out]
  induction l with
  | nil => rfl
  | cons q l ih =>
    cases q with
    | inl t => cases t with
      | inl t => exact congrArg (terminal t*·) ih
      | inr j =>
        simp only [expr,Expr.eval,readSlot kr r hr j Sum.inl (Sum.elim (Branch.values terminal kr r) (Branch.values terminal kb b)) (fun _ => rfl),groupValue,List.flatMap_cons,
          List.map_append,List.prod_append,readAt,Sum.elim_inl,Contexts.block,Sum.elim_inr] at ih ⊢
        rw [ih]
    | inr j =>
      simp only [expr,Expr.eval,readSlot kb b hb j Sum.inr (Sum.elim (Branch.values terminal kr r) (Branch.values terminal kb b)) (fun _ => rfl),groupValue,List.flatMap_cons,
        List.map_append,List.prod_append,readAt,Sum.elim_inr] at ih ⊢
      rw [ih]

#print axioms fill_value
#print axioms expr_eval
end WNPlane.MarkedTemplate
