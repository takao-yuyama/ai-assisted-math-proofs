import WNExchangeFieldRectangle

/-! Split the product of the column donors before and after the grammar's
chosen column. Both multipliers depend only on the frozen columns. -/
namespace WellNestedWordProblem.Exchange.ColumnProduct
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.FieldRectangle WellNestedWordProblem.Exchange.GrammarCorners
variable {m : Nat} {G X : Type} [Group G]

structure Slice (k : Fin m) where
  before : List (Fin m)
  after_ : List (Fin m)
  shape : List.finRange m=before++k::after_
  previous : k∉before
  later : k∉after_

theorem slice (k : Fin m) : Nonempty (Slice k) := by
  have split {A : Type} (j : A) (xs : List A) (mem : j∈xs) : ∃a b,xs=a++j::b := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨[],_,rfl⟩
      · obtain ⟨a,b,h⟩ := ih tail; exact ⟨x::a,b,congrArg (x::·) h⟩
  obtain ⟨l,r,eq⟩ := split k (List.finRange m) (List.mem_finRange _)
  have nd := List.nodup_finRange m
  rw [eq] at nd
  obtain ⟨_,rest,apart⟩ := List.nodup_append.mp nd
  exact ⟨⟨l,r,eq,(fun mem => apart k mem k (by simp) rfl),(List.nodup_cons.mp rest).1⟩⟩

def frozen (k : Fin m) (change : Fin m→X→G) (r : {j : Fin m // j≠k}→X) (j : Fin m) :=
  if h : j≠k then change j (r ⟨j,h⟩) else 1

theorem segment (k : Fin m) (r : {j : Fin m // j≠k}→X) (change : Fin m→X→G) (ls : List (Fin m)) (ne : k∉ls) (x : X) :
    ls.map (fun j => change j (put k r x j))=ls.map (frozen k change r) := by
  apply List.map_congr_left
  intro j hj
  have h : j≠k := fun eq => ne (eq ▸ hj)
  simp [frozen,h,put,Equiv.funSplitAt,Equiv.piSplitAt]

theorem formula (k : Fin m) (s : Slice k) (change : Fin m→X→G) (r : {j : Fin m // j≠k}→X) (x : X) :
    ((List.finRange m).map (fun j => change j (put k r x j))).prod=
      (s.before.map (frozen k change r)).prod * change k x * (s.after_.map (frozen k change r)).prod := by
  rw [s.shape,List.map_append,List.map_cons,List.prod_append,List.prod_cons,put_same,
    segment _ _ _ _ s.previous,segment _ _ _ _ s.later,mul_assoc]

#print axioms formula
end WellNestedWordProblem.Exchange.ColumnProduct
