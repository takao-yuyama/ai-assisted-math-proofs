import WNGraphPairSparseCuts
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type} [DecidableEq E]

def avoids (a:Direction E) (l:List (Direction E)) := ∀d∈l,d.1≠a.1

omit [DecidableEq E] in
private theorem avoids_cons {a d:Direction E} {l:List (Direction E)} (hd:d.1≠a.1) (hl:avoids a l) :
    avoids a (d::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|mem
  · exact hd
  · exact hl _ mem

theorem avoids_of_zero (a:Direction E) (l:List (Direction E)) (zero:multiplicity a l=0) : avoids a l := by
  induction l with
  | nil => simp [avoids]
  | cons d l ih =>
    by_cases same:d.1=a.1
    · simp [multiplicity,same] at zero
    · exact avoids_cons same (ih (by simpa [multiplicity,same] using zero))

theorem first_occurrence (a:Direction E) (l:List (Direction E)) (live:0<multiplicity a l) :
    ∃u d v,l=u++d::v ∧ avoids a u ∧ d.1=a.1 ∧ multiplicity a l=multiplicity a v+1 := by
  induction l with
  | nil => simp [multiplicity] at live
  | cons x l ih =>
    by_cases same:x.1=a.1
    · exact ⟨[],x,l,rfl,by simp [avoids],same,by simp [multiplicity,same,Nat.add_comm]⟩
    · obtain ⟨u,d,v,eq,silent,match_,count⟩:=ih (by simpa [multiplicity,same] using live)
      exact ⟨x::u,d,v,congrArg (List.cons x) eq,avoids_cons same silent,match_,by simpa [multiplicity,same] using count⟩

/-- A cyclic conjugate starting at the first marked occurrence.
All letters between the displayed occurrences belong to the free
factor obtained by deleting the generator. -/
theorem cyclic_sparse (a:Direction E) (l:List (Direction E)) (small:multiplicity a l≤2) :
    avoids a l ∨
    (∃d u,d.1=a.1 ∧ avoids a u ∧ ∃g:FreeGroup E,g⁻¹*eval l*g=letter d*eval u) ∨
    ∃d e u v,d.1=a.1 ∧ e.1=a.1 ∧ avoids a u ∧ avoids a v ∧
      ∃g:FreeGroup E,g⁻¹*eval l*g=letter d*eval u*letter e*eval v := by
  by_cases no:multiplicity a l=0
  · exact Or.inl (avoids_of_zero a l no)
  obtain ⟨u,d,v,eq,hu,hd,count⟩:=first_occurrence a l (by omega)
  have append {x y:List (Direction E)} (hx:avoids a x) (hy:avoids a y) : avoids a (x++y) := by
    intro z hz; exact (List.mem_append.mp hz).elim (hx z) (hy z)
  by_cases one:multiplicity a v=0
  · refine Or.inr (Or.inl ⟨d,v++u,hd,append (avoids_of_zero a v one) hu,eval u,?_⟩)
    rw [eq,eval_append,eval_cons,eval_append]; group
  obtain ⟨p,e,q,ep,pend,he,qn⟩:=first_occurrence a v (by omega)
  refine Or.inr (Or.inr ⟨d,e,p,q++u,hd,he,pend,append (avoids_of_zero a q (by omega)) hu,eval u,?_⟩)
  rw [eq,ep,eval_append,eval_cons,eval_append,eval_cons,eval_append]; group

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.cyclic_sparse
