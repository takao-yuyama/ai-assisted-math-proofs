import WNBranchLinear
import WNBranchSemantics

/-! The action of the finite-slot monoid on a derivable tuple agrees
with plugging the words themselves into the branch, letter by letter. -/
namespace WellNestedWordProblem.PathCoefficients.Branch
open WellNestedMCFG WellNestedWordProblem.OrderedBranch WNPlane.Contexts
variable {T N G A : Type} [Group G]

theorem row_getD (l : List (List A)) (i : ℕ) : row l i=l.getD i [] := by
  induction l generalizing i with
  | nil => simp [row,List.getD_eq_getElem?_getD]
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

def values (ev : T→G) (k : ℕ) (w : Tuple T) (i : Fin k) : G := ((w.getD i []).map ev).prod

private theorem pad_values (ev : T→G) (k : ℕ) (w : Tuple T) (bound : w.length≤k) (j : ℕ) :
    padded k (values ev k w) j=((w.getD j []).map ev).prod := by
  by_cases hi : j<k
  · simp [padded,hi,values]
  · have hj : w.length≤j := by omega
    simp [padded,hi,List.getD_eq_getElem?_getD,List.getElem?_eq_none hj]

private theorem plug_row (ev : T→G) (w : Tuple T) (l : List (T⊕ℕ)) :
    ((l.flatMap (block (fun t => [t]) w)).map ev).prod=
      (l.map (Sum.elim ev (fun j => ((w.getD j []).map ev).prod))).prod := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s with
    | inl t => exact congrArg (ev t*·) ih
    | inr j =>
      change ((w.getD j [] ++ _).map ev).prod=_
      rw [List.map_append,List.prod_append]; exact congrArg (((w.getD j []).map ev).prod*·) ih

theorem compiled_plug (ev : T→G) (k : ℕ) (O : Tuple (T⊕ℕ)) (nd : (indices O).Nodup)
    (w : Tuple T) (bound : w.length≤k) (i : Fin k) :
    ((compile ev k O nd).row i).value (values ev k w)=values ev k (plug O w) i := by
  change (Raw.compile ev k (row O i)).value _=_
  rw [Raw.compile_value,row_getD]
  have eq := funext (pad_values ev k w bound)
  rw [eq]
  unfold values plug mapWords
  have get := WNPlane.getD_map (List.flatMap (block (fun t => [t]) w)) O i []
  change (O.map _).getD i []=_ at get
  rw [get,plug_row]

theorem step_lifts {Γ : Grammar T N} (wn : Γ.WellNested) (p : Rule T N) (rule : p∈Γ.rules)
    (i : ℕ) (valid : i<p.body.length) (args : List (Tuple T)) (fixed : List.Forall₂ Γ.Derives p.body args)
    (ev : T→G) (k : ℕ) (w : Tuple T) (ok : Γ.Derives p.body[i] w) (bound : Γ.arity p.body[i]≤k) :
    ∃z : Tuple T,Γ.Derives p.head z ∧ ∀j : Fin k,
      ((layerSubstitution wn p rule i valid args ev k).row j).value (values ev k w)=values ev k z j := by
  let z := plug (layer p i args) w
  have live : i<args.length := by simpa only [←fixed.length_eq] using valid
  refine ⟨z,?_,fun j => compiled_plug ev k _ _ w (ok.arity.trans_le bound) j⟩
  dsimp [z]
  rw [layer_plug p i args live]
  exact .step p rule _ (replace_arg fixed i valid w ok)

#print axioms compiled_plug
#print axioms step_lifts
end WellNestedWordProblem.PathCoefficients.Branch
