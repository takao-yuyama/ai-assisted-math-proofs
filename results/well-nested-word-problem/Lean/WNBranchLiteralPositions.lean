import WNBranchCircleEquation
import WNEndpointArcs

/-! Literal intervals of a tuple substituted into an ordered grammatical
hole. Even when some words are empty, the endpoints refer to positions
in the original word and the intervals count exactly the marked letters
of their corresponding components. -/
namespace WellNestedWordProblem.OrderedBranch.Literal
open WellNestedMCFG WNPlane.Contexts WellNestedWordProblem.OrderedBranch.Circular WellNestedWordProblem.EndpointArcs
variable {T N : Type}

def piece (r:Tuple T) (p:ℕ×List T) := r.getD p.1 [] ++ p.2
def spelling (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) := pre ++ l.flatMap (piece r)
def before (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:ℕ) := spelling r pre (l.take i)

theorem rendered (r:Tuple T) (w:List (T⊕ℕ)) :
    w.flatMap (block (fun t => [t]) r)=spelling r (parse w).front (parse w).afters := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl t => exact congrArg (t::·) ih
    | inr j => simpa [block,spelling,piece,parse,List.append_assoc] using congrArg (r.getD j [] ++ ·) ih

theorem next_before (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:Fin l.length) :
    before r pre l (i.val+1)=before r pre l i.val ++ r.getD l[i].1 [] ++ l[i].2 := by
  unfold before spelling
  rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append]
  simp [piece,List.append_assoc]

theorem cut (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:Fin l.length) :
    ∃tail:List T, spelling r pre l=before r pre l i.val ++ (r.getD l[i].1 [] ++ tail) := by
  refine ⟨l[i].2 ++ (l.drop (i.val+1)).flatMap (piece r),?_⟩
  have eq := congrArg (spelling r pre) (List.take_append_drop i.val l)
  unfold spelling at eq
  rw [List.flatMap_append,List.drop_eq_getElem_cons i.isLt,List.flatMap_cons] at eq
  simpa [before,spelling,piece,List.append_assoc] using eq.symm

/-- Prefix, literal red interval, and suffix in the unrotated word. -/
theorem positions (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:Fin l.length) :
    let word := spelling r pre l
    let front := before r pre l i.val
    let red := r.getD l[i].1 []
    let lo := front.length
    let hi := lo+red.length
    lo≤hi ∧ hi≤word.length ∧ word.take lo=front ∧ word.take hi=front++red ∧
      (word.drop lo).take (hi-lo)=red := by
  obtain ⟨tail,eq⟩ := cut r pre l i
  dsimp only
  rw [eq]
  simp [List.take_length_add_append]

theorem marked_interval (mark:T→Bool) (r:Tuple T) (pre:List T) (l:List (ℕ×List T)) (i:Fin l.length) :
    let lo := (before r pre l i.val).length
    let red := r.getD l[i].1 []
    intervalMass ((spelling r pre l).map mark) lo (lo+red.length)=(red.map mark).count true := by
  dsimp only
  have eq := (positions r pre l i).2.2.2.2
  unfold intervalMass
  rw [←List.map_drop,←List.map_take,eq]

theorem branch_positions {Γ:Grammar T N} (wn:Γ.WellNested) {a O} (ctx:Branch Γ a O) (r:Tuple T) :
    let w := O.flatten.flatMap (block (fun t => [t]) r)
    let z := parse O.flatten
    z.afters.map Prod.fst=List.range (Γ.arity a) ∧
    w=spelling r z.front z.afters ∧
    ∀i:Fin z.afters.length, z.afters[i].1=i.val := by
  dsimp only
  have order := (keys O.flatten).trans (branch_order wn ctx)
  refine ⟨order,rendered r O.flatten,?_⟩
  intro i
  have rep := List.getElem_of_eq order (i:=i.val) (by simpa using i.isLt)
  simpa using rep

#print axioms positions
#print axioms marked_interval
#print axioms branch_positions
end WellNestedWordProblem.OrderedBranch.Literal
