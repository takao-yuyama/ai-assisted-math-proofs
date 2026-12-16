import WNBranchCircularPlug
import WNBranchValues

/-! The circular exterior tuple of an actual grammatical branch, before
and after applying one selected grammar rule. Its group values are
computed by the normalized blue substitution. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
open WellNestedMCFG WNPlane.Contexts
open WellNestedWordProblem.PathCoefficients
variable {T N G : Type} [Group G]

def exterior (O : Tuple (T⊕ℕ)) : Tuple T := (circle O.flatten).map Prod.snd

theorem indexed {l : List (ℕ×List T)} {n : ℕ} (order : l.map Prod.fst=List.range n)
    (p : ℕ×List T) (hp : p∈l) : (l.map Prod.snd).getD p.1 []=p.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have len : l.length=n := by simpa using congrArg List.length order
  have small : i<n := len ▸ hi
  have idx : l[i].1=i := by
    have h := congrArg (fun ks : List ℕ => ks.getD i 0) order
    simpa [List.getD_eq_getElem?_getD,hi,small] using h
  simp [idx,List.getD_eq_getElem?_getD,hi]

theorem exterior_length {Γ : Grammar T N} (wn : Γ.WellNested) {a O} (ctx : Branch Γ a O) :
    (exterior O).length=Γ.arity a := by
  have eq := (circle_keys O.flatten).trans (branch_order wn ctx)
  simpa [exterior] using congrArg List.length eq

theorem one_step_words {Γ : Grammar T N} (wn : Γ.WellNested) {a O} (ctx : Branch Γ a O)
    (I : Tuple (T⊕ℕ)) :
    exterior (compose O I)=plug (blueRows (fun i => I.getD i []) (List.range (Γ.arity a))) (exterior O) := by
  let rows (i : ℕ) := I.getD i []
  let gaps := circle O.flatten
  let g (i : ℕ) := (exterior O).getD i []
  have ord : gaps.map Prod.fst=List.range (Γ.arity a) := (circle_keys _).trans (branch_order wn ctx)
  have live : (parse O.flatten).afters≠[] := by
    intro none_
    have eq := (keys O.flatten).trans (branch_order wn ctx)
    have impossible := congrArg List.length eq
    simp [none_] at impossible
    exact (Nat.ne_of_gt (Γ.arity_pos a)) impossible.symm
  have ok (p) (hp : p∈gaps) : g p.1=p.2 := indexed ord p hp
  have update := congrArg (List.map Prod.snd) (plug_circular rows O.flatten live g ok)
  have actual : (compose O I).flatten=O.flatten.flatMap (fill rows) := by
    unfold compose mapWords
    rw [MCFG.Regroup.flatten_map_flatMap]
    rfl
  change (circle ((compose O I).flatten)).map Prod.snd=_
  rw [actual]
  rw [show (circle O.flatten).map Prod.fst=List.range (Γ.arity a) from ord] at update
  simpa only [blueRows,plug,mapWords,List.map_map,Function.comp_def,readPair,assignment,block,rows,g] using update

theorem one_step_values {Γ : Grammar T N} (wn : Γ.WellNested) {a O} (ctx : Branch Γ a O)
    (I : Tuple (T⊕ℕ)) (ev : T→G) (k : ℕ) (bound : Γ.arity a≤k) (j : Fin k) :
    ((substitution ev k (fun i => I.getD i []) (List.range (Γ.arity a)) List.nodup_range).row j).value
        (WellNestedWordProblem.PathCoefficients.Branch.values ev k (exterior O)) =
        WellNestedWordProblem.PathCoefficients.Branch.values ev k (exterior (compose O I)) j := by
  rw [one_step_words wn ctx I]
  exact WellNestedWordProblem.PathCoefficients.Branch.compiled_plug ev k _ _ _ ((exterior_length wn ctx).trans_le bound) j

#print axioms one_step_words
#print axioms one_step_values
end WellNestedWordProblem.OrderedBranch.Circular
