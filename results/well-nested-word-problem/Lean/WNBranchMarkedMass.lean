import WNBranchLiteralPositions
import KanazawaSalvati.Contribution

namespace WellNestedWordProblem.OrderedBranch.Literal
open WellNestedMCFG WellNestedWordProblem.OrderedBranch.Circular WellNestedWordProblem.EndpointArcs

theorem sum_fin_components {T:Type} (m:T→ℕ) (r:Tuple T) {s:ℕ} (length:r.length=s) :
    (∑i:Fin s,MCFG.value m (r.getD i.val []))=MCFG.value m r.flatten := by
  subst s
  rw [←List.sum_ofFn,MCFG.value_flatten]
  apply congrArg List.sum
  have eq := congrArg (List.map (MCFG.value m)) (List.ofFn_getElem (xs:=r))
  rw [List.map_ofFn] at eq
  convert eq using 1
  apply congrArg List.ofFn
  funext i
  simp [Function.comp_def,List.getD_eq_getElem?_getD,i.isLt]

theorem marked_mass {T:Type} (mark:T→Bool) (r:Tuple T) (pre:List T) (l:List (ℕ×List T))
    {s:ℕ} (len:l.length=s) (rl:r.length=s) (keys:∀i:Fin l.length,l[i].1=i.val) :
    (∑i:Fin s,(intervalMass ((spelling r pre l).map mark) (before r pre l i.val).length
      ((before r pre l i.val).length+(r.getD i.val []).length):ℤ))=
      (MCFG.value (fun t => if mark t then 1 else 0) r.flatten:ℕ) := by
  have cnt (w:List T) : (w.map mark).count true=MCFG.value (fun t => if mark t then 1 else 0) w := by
    induction w with
    | nil => rfl
    | cons x w ih => cases h:mark x <;> simp [h,ih,List.count_cons,Nat.add_comm]
  have eq (i:Fin s) : intervalMass ((spelling r pre l).map mark) (before r pre l i.val).length
        ((before r pre l i.val).length+(r.getD i.val []).length)=MCFG.value (fun t => if mark t then 1 else 0) (r.getD i.val []) := by
    let j:Fin l.length := ⟨i.val,len ▸ i.isLt⟩
    have h := marked_interval mark r pre l j
    dsimp only at h
    rw [keys j] at h
    exact h.trans (cnt _)
  simp_rw [eq]
  exact_mod_cast sum_fin_components (fun t => if mark t then 1 else 0) r rl

#print axioms marked_mass
end WellNestedWordProblem.OrderedBranch.Literal
