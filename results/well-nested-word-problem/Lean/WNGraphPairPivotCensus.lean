import WNGraphPairPivotFactor
namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid WellNestedWordProblem.GraphPair.PeripheralHNN
variable {I E:Type} [DecidableEq E]

/-- The support of a generator with total multiplicity at most two.
The single-row case records the precise multiplicity. -/
theorem pivot_census [Fintype I] (a:Direction E) (w:Multiword I E) (two:(∑i,multiplicity a (w i))≤2) :
    (∀i,multiplicity a (w i)=0) ∨
    (∃i,(multiplicity a (w i)=1 ∨ multiplicity a (w i)=2) ∧ ∀k,k≠i → multiplicity a (w k)=0) ∨
    ∃i j,i≠j ∧ multiplicity a (w i)=1 ∧ multiplicity a (w j)=1 ∧ ∀k,k≠i → k≠j → multiplicity a (w k)=0 := by
  classical
  let f (i:I):=multiplicity a (w i)
  have bound (s:Finset I):(∑j∈s,f j)≤2:=(Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun j _ _=>Nat.zero_le (f j))).trans two
  by_cases missing:∀i,f i=0
  · exact Or.inl missing
  obtain ⟨i,hi⟩:=not_forall.mp missing
  by_cases second:∃j,j≠i ∧ f j≠0
  · obtain ⟨j,ji,hj⟩:=second
    have pair:=bound {j,i}
    simp [ji] at pair
    have onei:f i=1:=by omega
    have onej:f j=1:=by omega
    refine Or.inr (Or.inr ⟨i,j,Ne.symm ji,onei,onej,?_⟩)
    intro k ki kj
    have triple:=bound {k,j,i}
    simp [ki,kj,ji,onei,onej] at triple
    exact (show f k=0 by omega)
  · have le:=bound {i}; simp at le
    refine Or.inr (Or.inl ⟨i,(show f i=1 ∨ f i=2 by omega),fun k ki=>?_⟩)
    exact not_ne_iff.mp (fun h=>second ⟨k,ki,h⟩)

omit [DecidableEq E] in
private theorem silent_append {a:Direction E} {u v:List (Direction E)} (hu:avoids a u) (hv:avoids a v) : avoids a (u++v) := by
  intro d mem
  exact (List.mem_append.mp mem).elim (hu d) (hv d)

theorem exact_one (a:Direction E) (w:List (Direction E)) (count:multiplicity a w=1) :
    let A:=Remaining a.1
    ∃g:Whole A,∃s:Bool,∃b:A,g⁻¹*pivotFactor a.1 (eval w)*g=signedStable A s*Coprod.inl b := by
  obtain ⟨u,d,v,eq,hu,hd,n⟩:=first_occurrence a w (by omega)
  have silent:=silent_append (avoids_of_zero a v (by omega)) hu
  obtain ⟨b,hb⟩:=absent_base a (v++u) silent
  refine ⟨pivotFactor a.1 (eval u),d.2,b,?_⟩
  have rotated:(eval u)⁻¹*eval w*eval u=letter d*eval (v++u) := by
    rw [eq,eval_append,eval_cons,eval_append]; group
  simpa only [map_mul,map_inv,pivot_letter _ d hd,hb] using (congrArg (pivotFactor a.1) rotated)

theorem exact_two (a:Direction E) (w:List (Direction E)) (count:multiplicity a w=2) :
    let A:=Remaining a.1
    ∃g:Whole A,∃s t:Bool,∃b c:A,g⁻¹*pivotFactor a.1 (eval w)*g=
      signedStable A s*Coprod.inl b*signedStable A t*Coprod.inl c := by
  obtain ⟨u,d,v,eq,hu,hd,n⟩:=first_occurrence a w (by omega)
  obtain ⟨l,e,r,eq',hl,he,n'⟩:=first_occurrence a v (by omega)
  obtain ⟨b,hb⟩:=absent_base a l hl
  obtain ⟨c,hc⟩:=absent_base a (r++u) (silent_append (avoids_of_zero a r (by omega)) hu)
  refine ⟨pivotFactor a.1 (eval u),d.2,e.2,b,c,?_⟩
  have rotated:(eval u)⁻¹*eval w*eval u=letter d*eval l*letter e*eval (r++u) := by
    rw [eq,eq',eval_append,eval_cons,eval_append,eval_cons,eval_append]; group
  simpa only [map_mul,map_inv,pivot_letter _ d hd,pivot_letter _ e he,hb,hc] using (congrArg (pivotFactor a.1) rotated)

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.pivot_census
#print axioms WellNestedWordProblem.GraphPair.Whitehead.exact_two
