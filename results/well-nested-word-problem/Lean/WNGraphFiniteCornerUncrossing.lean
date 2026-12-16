import WNGraphFiniteCutReplacement
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Swap the two colours on a finite component of one difference.
This decreases the combined weight strictly if it meets the opposite
difference across an edge. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph
open scoped BigOperators

variable {X : Type} (D : SimpleGraph X) {F : Set X} [D.LocallyFinite]

theorem touchingEdges_finite (finite : F.Finite) : (touchingEdges D F).Finite :=
  ((closedNeighborhood_finite finite).prod (closedNeighborhood_finite finite)).subset
    (fun _ h => endpoints_mem_closedNeighborhood h)

private noncomputable def edgeContribution (S : Set X) (e : X × X) : ℕ := by
  classical
  exact if e ∈ crossingEdges D S then 1 else 0

private theorem localCutWeight_eq_sum (finite : F.Finite) (S : Set X) :
    localCutWeight D F S = ∑ e ∈ (touchingEdges_finite D finite).toFinset, edgeContribution D S e := by
  classical
  let touches := touchingEdges_finite D finite
  have small : (crossingEdges D S ∩ touchingEdges D F).Finite := touches.inter_of_right _
  have counted : touches.toFinset.filter (fun e => e ∈ crossingEdges D S) = small.toFinset := by
    ext e
    simp only [Finset.mem_filter,Set.Finite.mem_toFinset,mem_inter_iff,and_comm]
  change (crossingEdges D S ∩ touchingEdges D F).ncard = _
  rw [Set.ncard_eq_toFinset_card _ small,← counted]
  simp only [Finset.card_filter,edgeContribution]

omit [D.LocallyFinite] in
theorem crossingEdges_sdiff_corner_subset {A B C : Set X} (subset : C ⊆ A \ B)
    (closed : ∀ ⦃x y⦄, x ∈ C → D.Adj x y → y ∈ A \ B → y ∈ C) :
    crossingEdges D (A \ C) ⊆ crossingEdges D A ∪ crossingEdges D B := by
  rintro ⟨x,y⟩ ⟨edge,⟨xa,xc⟩,yn⟩
  by_cases ya : y ∈ A
  · have yc : y ∈ C := by
      by_contra no
      exact yn ⟨ya,no⟩
    have xb : x ∈ B := by
      by_contra no
      exact xc (closed yc edge.symm ⟨xa,no⟩)
    exact Or.inr ⟨edge,xb,(subset yc).2⟩
  · exact Or.inl ⟨edge,xa,ya⟩

omit [D.LocallyFinite] in
theorem crossingEdges_union_corner_subset {A B C : Set X} (subset : C ⊆ A \ B)
    (closed : ∀ ⦃x y⦄, x ∈ C → D.Adj x y → y ∈ A \ B → y ∈ C) :
    crossingEdges D (B ∪ C) ⊆ crossingEdges D A ∪ crossingEdges D B := by
  rintro ⟨x,y⟩ ⟨edge,xb | xc,yn⟩
  · exact Or.inr ⟨edge,xb,fun h => yn (Or.inl h)⟩
  · exact Or.inl ⟨edge,(subset xc).1,fun h => yn (Or.inr (closed xc edge ⟨h,fun hy => yn (Or.inl hy)⟩))⟩

/-- In a finite subset of `A \ B` closed under neighbouring vertices of
`A \ B`, the two colours can be swapped without increasing the sum of
the two weights. Minimum weight forbids any edge to `B \ A`. -/
theorem localCutWeight_uncross_difference_component {A B C : Set X}
    (finite : F.Finite) (support : C ⊆ F) (subset : C ⊆ A \ B)
    (closed : ∀ ⦃x y⦄, x ∈ C → D.Adj x y → y ∈ A \ B → y ∈ C)
    (minA : localCutWeight D F A ≤ localCutWeight D F (A \ C))
    (minB : localCutWeight D F B ≤ localCutWeight D F (B ∪ C)) :
    localCutWeight D F (A \ C) = localCutWeight D F A ∧
      localCutWeight D F (B ∪ C) = localCutWeight D F B ∧
      ∀ ⦃x y⦄, x ∈ C → y ∈ B \ A → ¬ D.Adj x y := by
  classical
  let E := (touchingEdges_finite D finite).toFinset
  let after (e : X × X) := edgeContribution D (A \ C) e + edgeContribution D (B ∪ C) e
  let before (e : X × X) := edgeContribution D A e + edgeContribution D B e
  have compare (e : X × X) (he : e ∈ E) : after e ≤ before e := by
    obtain ⟨x,y⟩ := e
    have xy := ((touchingEdges_finite D finite).mem_toFinset.mp he).1
    by_cases hit : x ∈ C ∨ y ∈ C
    · rcases hit with left | right
      · obtain ⟨xa,xb⟩ := subset left
        have atY : y ∈ C ↔ y ∈ A ∧ y ∉ B := ⟨fun h => subset h,closed left xy⟩
        by_cases ya : y ∈ A <;> by_cases yb : y ∈ B <;>
          simp [after,before,edgeContribution,crossingEdges,xy,left,xa,xb,atY,ya,yb]
      · obtain ⟨ya,yb⟩ := subset right
        have atX : x ∈ C ↔ x ∈ A ∧ x ∉ B := ⟨fun h => subset h,closed right xy.symm⟩
        by_cases xa : x ∈ A <;> by_cases xb : x ∈ B <;>
          simp [after,before,edgeContribution,crossingEdges,xy,right,ya,yb,atX,xa,xb]
    · have hx : x ∉ C := fun h => hit (Or.inl h)
      have hy : y ∉ C := fun h => hit (Or.inr h)
      have sameA : (x,y) ∈ crossingEdges D (A \ C) ↔ (x,y) ∈ crossingEdges D A := by
        simp [crossingEdges,hx,hy]
      have sameB : (x,y) ∈ crossingEdges D (B ∪ C) ↔ (x,y) ∈ crossingEdges D B := by
        simp [crossingEdges,hx,hy]
      by_cases ha : (x,y) ∈ crossingEdges D A <;> by_cases hb : (x,y) ∈ crossingEdges D B <;>
        simp [after,before,edgeContribution,sameA,sameB,ha,hb]
  have expand (S : Set X) :
      localCutWeight D F S = ∑ e ∈ E, edgeContribution D S e := localCutWeight_eq_sum D finite S
  have weight := Finset.sum_le_sum compare
  simp only [after,before,Finset.sum_add_distrib,← expand] at weight
  refine ⟨by omega,by omega,?_⟩
  intro x y hx hy edge
  have yn : y ∉ C := fun h => hy.2 (subset h).1
  have small : after (x,y) < before (x,y) := by
    simp [after,before,edgeContribution,crossingEdges,edge,hx,yn,(subset hx).1,(subset hx).2,hy.1,hy.2]
  have strict := Finset.sum_lt_sum compare
    ⟨(x,y),(touchingEdges_finite D finite).mem_toFinset.mpr ⟨edge,Or.inl (support hx)⟩,small⟩
  simp only [after,before,Finset.sum_add_distrib,← expand] at strict
  exact strict.not_ge (Nat.add_le_add minA minB)

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.localCutWeight_uncross_difference_component
