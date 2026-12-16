import WNBranchLiteralPositions
import WNPlaneRowProducts

namespace WellNestedWordProblem.OrderedBranch.Literal
open WellNestedMCFG WellNestedWordProblem.OrderedBranch.Circular WellNestedWordProblem.EndpointArcs WNPlane.RowProducts
attribute [local instance] WNPlane.projectInstance
variable {T G : Type} [Group G]

/-- A red step followed by a blue step fixes all visited group vertices,
including the step wrapping through the original starting position. -/
theorem circle_visits {n:ℕ} (lo hi red blue:Fin (n+1)→G)
    (redStep:∀i,hi i=lo i*red i) (blueStep:∀i,lo (finRotate _ i)=hi i*blue i) :
    ∀i,hi i=hi 0*partialProduct (fun j => blue j*red (finRotate _ j)) i.val ∧
      lo (finRotate _ i)=(hi 0*partialProduct (fun j => blue j*red (finRotate _ j)) i.val)*blue i := by
  let v (i:Fin (n+1)) := blue i*red (finRotate _ i)
  have step (i:Fin (n+1)) : hi (finRotate _ i)=hi i*v i := by
    rw [redStep,blueStep]; exact mul_assoc ..
  have atIndex (k:ℕ) (bound:k<n+1) : hi ⟨k,bound⟩=hi 0*partialProduct v k := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i:Fin (n+1) := ⟨k,by omega⟩
      have nxt : finRotate _ i=⟨k+1,bound⟩ := finRotate_of_lt (by omega)
      rw [←nxt,step,show hi i=_ from ih i.isLt,WNPlane.RowProducts.succ v i,mul_assoc]
  intro i
  exact ⟨atIndex i.val i.isLt,(blueStep i).trans (congrArg (·*blue i) (atIndex i.val i.isLt))⟩

omit [Group G] in
theorem trailing_get (pre:List T) (l:List (ℕ×List T)) (i:ℕ) (h:i<l.length) :
    ((trailing pre l).getD i (0,[])).2=(l.getD i (0,[])).2 ++ (if i+1=l.length then pre else []) := by
  induction l generalizing i with
  | nil => simp at h
  | cons p ps ih =>
    cases ps with
    | nil =>
      have e:i=0 := by simpa using h
      subst i; simp [trailing,List.getD_eq_getElem?_getD]
    | cons q qs =>
      cases i with
      | zero => simp [trailing,List.getD_eq_getElem?_getD]
      | succ i =>
        simpa [trailing,List.getD_eq_getElem?_getD] using ih i (by simpa using h)

#print axioms circle_visits
#print axioms trailing_get
end WellNestedWordProblem.OrderedBranch.Literal
