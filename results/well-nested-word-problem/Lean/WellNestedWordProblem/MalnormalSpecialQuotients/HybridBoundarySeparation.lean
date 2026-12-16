import WellNestedWordProblem.MalnormalSpecialQuotients.TreeWallSideGluing
import Mathlib.Data.Set.Card

/-! A boundary between two vertex spaces can retain both copies
of the collar. A matched wall reads its own side on each copy.
Finite disagreement at a single pair of corresponding points
then gives finite separation across the two copies. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

variable {L R W : Type}

def hybridBoundarySide (left : W→L→Bool) (right : W→R→Bool) (w : W) : L⊕R→Bool :=
  Sum.elim (left w) (right w)

private theorem disagreements_triangle {X : Type} (s : W→X→Bool) (a b c : X) :
    {w | s w a≠s w c}⊆{w | s w a≠s w b}∪{w | s w b≠s w c} := by
  intro w diff
  by_cases ab : s w a=s w b
  · exact .inr (fun bc=>diff (ab.trans bc))
  · exact .inl ab

theorem hybrid_boundary_separators_finite
    (left : W→L→Bool) (right : W→R→Bool)
    (leftFinite : ∀ x y,{w | left w x≠left w y}.Finite)
    (rightFinite : ∀ x y,{w | right w x≠right w y}.Finite)
    (x₀ : L) (y₀ : R) (near : {w | left w x₀≠right w y₀}.Finite)
    (x y : L⊕R) : {w | hybridBoundarySide left right w x≠hybridBoundarySide left right w y}.Finite := by
  let s := hybridBoundarySide left right
  let a : L⊕R := .inl x₀
  let b : L⊕R := .inr y₀
  have cross (u : L) (v : R) : {w | s w (.inl u)≠s w (.inr v)}.Finite := by
    have rightCross : {w | s w a≠s w (.inr v)}.Finite :=
      (near.union (rightFinite y₀ v)).subset (disagreements_triangle s a b (.inr v))
    exact ((leftFinite u x₀).union rightCross).subset (disagreements_triangle s (.inl u) a (.inr v))
  cases x with
  | inl u =>
    cases y with
    | inl u' => exact leftFinite u u'
    | inr v => exact cross u v
  | inr v =>
    cases y with
    | inl u =>
      exact (cross u v).subset (fun _ h=>Ne.symm h)
    | inr v' => exact rightFinite v v'

theorem hybrid_boundary_disagreement_is_supported
    (left : W→L→Bool) (right : W→R→Bool) (paired : L→R) (S : W→Set L)
    (locallyFinite : ∀ x,{w | x∈S w}.Finite)
    (agrees : ∀ w x,x∉S w → left w x=right w (paired x)) (x : L) :
    {w | left w x≠right w (paired x)}.Finite :=
  (locallyFinite x).subset (fun _ diff=>by by_contra out;exact diff (agrees _ x out))

/-- The number of disagreements across the collar differs
from the count on the left by at most the number supported
near the point paired with the right endpoint. -/
theorem hybrid_boundary_cross_distance_bounds
    (left : W→L→Bool) (right : W→R→Bool) (paired : L→R) (S : W→Set L)
    (leftFinite : ∀ x y,{w | left w x≠left w y}.Finite)
    (locallyFinite : ∀ x,{w | x∈S w}.Finite)
    (agrees : ∀ w x,x∉S w → left w x=right w (paired x)) (x y : L) :
    let leftCount := {w | left w x≠left w y}.ncard
    let crossCount := {w | hybridBoundarySide left right w (.inl x)≠hybridBoundarySide left right w (.inr (paired y))}.ncard
    let err := {w | y∈S w}.ncard
    crossCount≤leftCount+err ∧ leftCount≤crossCount+err := by
  let A : Set W := {w | left w x≠left w y}
  let B : Set W := {w | left w x≠right w (paired y)}
  let T : Set W := {w | y∈S w}
  have aFinite : A.Finite := leftFinite x y
  have tFinite : T.Finite := locallyFinite y
  have upper : B⊆A∪T := by
    intro w disagree
    by_cases touch : y∈S w
    · exact .inr touch
    · exact .inl (fun h=>disagree (h.trans (agrees w y touch)))
  have lower : A⊆B∪T := by
    intro w disagree
    by_cases touch : y∈S w
    · exact .inr touch
    · exact .inl (fun h=>disagree (h.trans (agrees w y touch).symm))
  have bFinite : B.Finite := (aFinite.union tFinite).subset upper
  exact ⟨(Set.ncard_le_ncard upper (aFinite.union tFinite)).trans (Set.ncard_union_le A T),
    (Set.ncard_le_ncard lower (bFinite.union tFinite)).trans (Set.ncard_union_le B T)⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.hybrid_boundary_separators_finite
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.hybrid_boundary_cross_distance_bounds
