import WNTwoRowSingleChanges

/-! Children confined to one row can all be reset simultaneously. The
opposite row stays fixed, so the circular equation fixes the first row.
Only the children with occurrences in both rows enter the block lemma. -/
namespace WellNestedWordProblem.TwoRowBlocks
variable {A I Y G:Type} [Group G] [DecidableEq I]

def evaluateCell (tag:A→Option I) (constant:A→G) (component:A→Y→G) (x:I→Y) (a:A) : G :=
  match tag a with
  | none => constant a
  | some i => component a (x i)

private def restrictTag (P:I→Prop) [DecidablePred P] : Option I→Option I
  | none => none
  | some i => if P i then some i else none

omit [DecidableEq I] in
private theorem restrict_sublist (P:I→Prop) [DecidablePred P] (tag:A→Option I) (w:List A) :
    (w.filterMap (restrictTag P ∘ tag)).Sublist (w.filterMap tag) := by
  induction w with
  | nil => exact .slnil
  | cons a w ih =>
    cases h:tag a with
    | none => simpa [Function.comp_def,h,restrictTag] using ih
    | some i =>
      by_cases ok:P i
      · simpa [Function.comp_def,h,restrictTag,ok] using ih.cons_cons i
      · simpa [Function.comp_def,h,restrictTag,ok] using ih.cons i

theorem generated_by_singles (tag:A→Option I) (constant:A→G) (component:A→Y→G)
    (u v:List A) (allowed:I→Y→Prop) (x₀ x:I→Y) (baseGood:∀i,allowed i (x₀ i)) (actualGood:∀i,allowed i (x i))
    (closed:∀y:I→Y,(∀i,allowed i (y i)) →
      rowProduct (evaluateCell tag constant component y) u*rowProduct (evaluateCell tag constant component y) v=1)
    (cross:∀a b:I,a≠b → ¬[a,b,a,b].Sublist ((u++v).filterMap tag)) (H:Subgroup G)
    (origin:rowProduct (evaluateCell tag constant component x₀) u∈H)
    (singles:∀i,rowProduct (evaluateCell tag constant component (Function.update x₀ i (x i))) u∈H) :
    rowProduct (evaluateCell tag constant component x) u∈H := by
  classical
  let P (i:I) := some i∈v.map tag
  let y (i:I) := if P i then x i else x₀ i
  let eval := evaluateCell tag constant component
  let cut := restrictTag P ∘ tag
  have yg (i:I) : allowed i (y i) := by dsimp [y]; split <;> first | apply actualGood | apply baseGood
  have veq : rowProduct (eval x) v=rowProduct (eval y) v := by
    apply congrArg List.prod (List.map_congr_left ?_)
    intro a ha
    cases h:tag a with
    | none => simp [eval,evaluateCell,h]
    | some i =>
      have hit:P i := List.mem_map.mpr ⟨a,ha,h⟩
      simp [eval,evaluateCell,h,y,hit]
  have ue : rowProduct (eval x) u=rowProduct (eval y) u := by
    apply mul_right_cancel (b:=rowProduct (eval y) v)
    rw [←veq,closed x actualGood,veq,closed y yg]
  rw [ue]
  have sep : Separated cut u := by
    apply separation_of_two_rows
    · intro a b ne bad
      have sub := bad.filterMap id
      have h : [a,b,a,b].Sublist ((u++v).filterMap cut) := by
        simpa [List.filterMap_map,Function.comp_def] using sub
      exact cross a b ne (h.trans (restrict_sublist P tag _))
    · intro i hi
      obtain ⟨a,ha,ht⟩ := List.mem_map.mp hi
      cases z:tag a with
      | none => simp [cut,Function.comp_def,z,restrictTag] at ht
      | some j =>
        by_cases e:P j
        · have eq:j=i := by simpa [cut,z,restrictTag,e] using ht
          subst j
          obtain ⟨b,hb,hbi⟩ := List.mem_map.mp e
          exact List.mem_map.mpr ⟨b,hb,by simp [cut,hbi,restrictTag,e]⟩
        · simp [cut,z,restrictTag,e] at ht
  have stable (a:A) (off:cut a=none) : eval y a=eval x₀ a := by
    cases z:tag a with
    | none => simp [eval,evaluateCell,z]
    | some i =>
      by_cases e:P i <;> simp_all [cut,restrictTag,eval,evaluateCell,z,y]
  have one (i:I) : rowProduct (oneChange cut (eval x₀) (eval y) i) u∈H := by
    by_cases active:P i
    · convert singles i using 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro a _
      cases z:tag a with
      | none => simp [cut,oneChange,restrictTag,eval,evaluateCell,z]
      | some j =>
        by_cases eq:j=i
        · subst j; simp [cut,oneChange,restrictTag,eval,evaluateCell,z,y,active]
        · by_cases live:P j <;> simp [cut,oneChange,restrictTag,eval,evaluateCell,z,y,eq,active,live]
    · convert origin using 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro a _
      cases z:tag a with
      | none => simp [cut,oneChange,restrictTag,eval,evaluateCell,z]
      | some j =>
        by_cases live:P j
        · have ne:j≠i := fun h => active (h ▸ live)
          simp [eval,cut,oneChange,z,restrictTag,live,ne]
        · simp [eval,cut,oneChange,z,restrictTag,live]
  simpa using single_changes H cut (eval x₀) (eval y) stable u 1 sep (by simpa using origin) (fun i => by simpa using one i)

#print axioms generated_by_singles
end WellNestedWordProblem.TwoRowBlocks
