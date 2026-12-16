import WNPathNextStage

/-! Transfer a uniform idempotent step to the product of a nonempty
list of actual graph substitutions of the specified idempotent type. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
variable {I G V E : Type} [Group G]

theorem Witness.target_mem {K : Type} {S R : Set (K→G)} {P : Set (Block G)} {x} (w : Witness S R P x) :
    x∈Closure S := by
  obtain ⟨F,closed,⟨h,rfl⟩,_,_⟩ := w
  exact closed h

theorem Successor.product {src dst : E→V} {edge : E→Linear G I} {d next : Stage G I}
    (step : Successor src dst edge d next) (u : V) (e : Idem I) (l : List (Linear G I))
    (nonempty : l≠[]) (all : ∀a∈l,a.shape=e.val ∧ d.Supports src dst edge u u a) :
    next.Supports src dst edge u u l.prod := by
  classical
  let S := Graph.coeffPaths src dst edge u u e.val
  let A := {a // a∈l}
  let _ : Finite A := l.finite_toSet.to_subtype
  choose x values witness using fun a : A => d.typed src dst edge (all _ a.property).2 (all _ a.property).1
  let t (i : A) : Closure S := ⟨x i,(witness i).target_mem⟩
  have eq (i : A) : Linear.fromTuple e.val (t i).val=i.val := values i
  have run (p : List A) (ne : p≠[]) : next.Supports src dst edge u u (p.map Subtype.val).prod := by
    cases p with
    | nil => exact (ne rfl).elim
    | cons a tail =>
      by_cases none : tail=[]
      · subst tail
        simpa using Stage.monotone step.oldRef step.oldPool (all _ a.property).2
      · let b := tail.getLast none
        let mid := tail.dropLast
        have split : tail=mid++[b] := (List.dropLast_append_getLast none).symm
        have w := step.idempotent u e A t a b mid witness
        let seq := sequence e.property (t a).val (t b).val ((mid.map t).map Subtype.val)
        have routeEq := sequence_route e.property S (t a) (t b) (mid.map t)
        refine ⟨e.val,seq,?_,?_⟩
        swap
        · dsimp only [seq]; rw [routeEq]; exact w
        change Linear.fromTuple e.val (sequence _ _ _ _)=_
        rw [sequence_product,split]
        simp [List.map_map,Function.comp_def,eq]
        rfl
  have att : l.attach≠[] := by simpa using nonempty
  simpa using run l.attach att

#print axioms Successor.product
end WellNestedWordProblem.PathCoefficients.Families
