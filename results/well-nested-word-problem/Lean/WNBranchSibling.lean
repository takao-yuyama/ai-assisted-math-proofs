import WNBranchSemantics

/-! In a successful external branch, replacing a sibling by another
derivable tuple changes words inside at most one circular gap. The
group value of that gap is equal for the two choices. -/
namespace WellNestedWordProblem.OrderedBranch
open WellNestedMCFG
open WellNestedWordProblem.SiblingGap (child)
variable {T N X : Type} [Group X]

def atomValue (ev : T→X) (args : List (Tuple T)) (s : Symbol T) := ((evalSymbol args s).map ev).prod

private theorem value_sub (ev : T→X) (args : List (Tuple T)) (xs : List (Symbol T)) :
    (xs.map (atomValue ev args)).prod=((xs.flatMap (evalSymbol args)).map ev).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [atomValue,List.prod_append,ih]

theorem in_branch {G : Grammar T N} (wn : G.WellNested) {p : Rule T N} (rule : p∈G.rules)
    {O} (branch : Branch G p.head O) (ev : T→X) (unit : ∀ w∈G.language,(w.map ev).prod=1)
    {a b : ℕ} (ne : a≠b) (u v : List (Tuple T)) (hu : List.Forall₂ G.Derives p.body u)
    (hv : List.Forall₂ G.Derives p.body v) (off : ∀i,i≠b → u.getD i []=v.getD i []) :
    ∃ l mid r, scope O p=l++mid++r ∧
      ((some b∉l.map child ∧ some b∉r.map child ∧ some a∉mid.map child ∧
        (mid.map (atomValue ev u)).prod=(mid.map (atomValue ev v)).prod) ∨
       (some b∉mid.map child ∧ some a∉l.map child ∧ some a∉r.map child ∧
        ((r++l).map (atomValue ev u)).prod=((r++l).map (atomValue ev v)).prod)) := by
  have one (args : List (Tuple T)) (good : List.Forall₂ G.Derives p.body args) :
      ((scope O p).map (atomValue ev args)).prod=1 := by
    rw [value_sub,scope_eval]
    exact unit _ (accepts branch _ (.step p rule args good))
  apply WellNestedWordProblem.SiblingGap.sibling_value (branch_interval wn rule branch ne) _ _ _ (one u hu) (one v hv)
  rintro (t|⟨i,j⟩) diff
  · rfl
  · have hi : i≠b := fun eq => diff (by rw [eq]; rfl)
    exact congrArg (fun rows : Tuple T => ((rows.getD j []).map ev).prod) (off i hi)

#print axioms in_branch
end WellNestedWordProblem.OrderedBranch
