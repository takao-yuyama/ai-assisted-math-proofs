import WNBranchCircleVisits

namespace WellNestedWordProblem.OrderedBranch.Literal
open WellNestedMCFG WellNestedWordProblem.EndpointArcs WellNestedWordProblem.OrderedBranch.Circular
open WNPlane.RowProducts
attribute [local instance] WNPlane.projectInstance
variable {T G : Type} [Group G]

def gap (pre:List T) (l:List (ℕ×List T)) (i:ℕ) :=
  (l.getD i (0,[])).2 ++ (if i+1=l.length then pre else [])
def low (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:ℕ) := (before r pre l i).length
def high (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:ℕ) := low r pre l i+(r.getD i []).length
def eval (e:T→G) (word:List T) := (word.map e).prod
@[simp] theorem eval_append (e:T→G) (u v:List T) : eval e (u++v)=eval e u*eval e v := by
  simp [eval]

theorem visits_of_spelling (e:T→G) (base:G) (marks:List Bool) (r:Tuple T) (pre:List T)
    (l:List (ℕ×List T)) {n:ℕ} (len:l.length=n+1) (keys:∀i:Fin l.length,l[i].1=i.val)
    (loop:eval e (spelling r pre l)=1) :
    let pos := fun i => (visit e base (spelling r pre l) marks i).1
    let u := fun i:Fin (n+1) => eval e (r.getD i.val [])
    let b := fun i:Fin (n+1) => eval e (gap pre l i.val)
    let anchor := pos (high r pre l 0)
    ∀i:Fin (n+1),pos (high r pre l i.val)=anchor*partialProduct (fun j => b j*u (finRotate _ j)) i.val ∧
      pos (low r pre l (finRotate _ i).val)=(anchor*partialProduct (fun j => b j*u (finRotate _ j)) i.val)*b i := by
  dsimp only
  let V (p:ℕ) := (visit e base (spelling r pre l) marks p).1
  let idx (i:Fin (n+1)):Fin l.length := ⟨i.val,by rw [len]; exact i.isLt⟩
  let u (i:Fin (n+1)) := eval e (r.getD i.val [])
  let b (i:Fin (n+1)) := eval e (gap pre l i.val)
  have lower (i:Fin (n+1)) : V (low r pre l i.val)=base*eval e (before r pre l i.val) := by
    change base*MullerSchupp.GrammarDifferences.read e _=_
    rw [WNPlane.ShortCoset.read_eval]
    exact congrArg (fun w => base*eval e w) (positions r pre l (idx i)).2.2.1
  have higher (i:Fin (n+1)) : V (high r pre l i.val)=base*eval e (before r pre l i.val ++ r.getD i.val []) := by
    change base*MullerSchupp.GrammarDifferences.read e _=_
    rw [WNPlane.ShortCoset.read_eval]
    have h := (positions r pre l (idx i)).2.2.2.1
    rw [keys (idx i)] at h
    exact congrArg (fun w => base*eval e w) h
  apply circle_visits (fun i => V (low r pre l i.val)) (fun i => V (high r pre l i.val)) u b
  · intro i
    rw [higher,lower,eval_append,mul_assoc]
  · intro i
    rw [lower,higher]
    have part := next_before r pre l (idx i)
    rw [keys (idx i)] at part
    change before r pre l (i.val+1)=before r pre l i.val++r.getD i.val []++l[idx i].2 at part
    have atGap : (l.getD i.val (0,[])).2=l[idx i].2 := by
      simp [List.getD_eq_getElem?_getD,(idx i).isLt,idx]
    by_cases last:i=Fin.last n
    · subst i
      rw [finRotate_last]
      have atEnd : before r pre l (n+1)=spelling r pre l := by simp [before,←len]
      change before r pre l (n+1)=_ at part
      rw [atEnd] at part
      have h := congrArg (eval e) part
      rw [loop,eval_append] at h
      dsimp only [b,gap]
      have first : before r pre l 0=pre := by simp [before,spelling]
      change base*eval e (before r pre l 0)=_
      rw [atGap,if_pos (by simp [len]),first,eval_append e (l[idx (Fin.last n)].2) pre]
      simpa only [mul_one,mul_assoc] using congrArg (fun g => base*g*eval e pre) h
    · have ne : i.val+1≠l.length := by
        have := Fin.val_lt_last last
        omega
      dsimp only [b,gap]
      rw [coe_finRotate_of_ne_last last,part,atGap,if_neg ne,List.append_nil,eval_append,mul_assoc]

#print axioms visits_of_spelling
end WellNestedWordProblem.OrderedBranch.Literal
