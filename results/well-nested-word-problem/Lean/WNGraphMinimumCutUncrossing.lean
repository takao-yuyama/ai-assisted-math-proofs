import WNGraphFiniteQuotientEnds
import WNGraphMinimumCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Edge-cardinality uncrossing for minimum cuts with the same ends. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph
open scoped BigOperators

variable {X : Type} {D : SimpleGraph X} {A B : Set X}

theorem crossingEdges_inter_subset :
    crossingEdges D (A ∩ B) ⊆ crossingEdges D A ∪ crossingEdges D B := by
  rintro ⟨x,y⟩ ⟨edge,⟨xa,xb⟩,yn⟩
  by_cases ya : y ∈ A
  · exact Or.inr ⟨edge,xb,fun yb => yn ⟨ya,yb⟩⟩
  · exact Or.inl ⟨edge,xa,ya⟩

theorem crossingEdges_union_subset :
    crossingEdges D (A ∪ B) ⊆ crossingEdges D A ∪ crossingEdges D B := by
  rintro ⟨x,y⟩ ⟨edge,xa | xb,yn⟩
  · exact Or.inl ⟨edge,xa,fun ya => yn (Or.inl ya)⟩
  · exact Or.inr ⟨edge,xb,fun yb => yn (Or.inr yb)⟩

/-- With no edge between the opposite differences, every oriented edge
has the same total multiplicity for the two cuts and for their meet
and join. -/
theorem crossingEdges_union_inter_of_no_adj_between_differences
    (noEdge : ∀ ⦃x y : X⦄, x ∈ A \ B → y ∈ B \ A → ¬ D.Adj x y) :
    crossingEdges D (A ∩ B) ∪ crossingEdges D (A ∪ B) = crossingEdges D A ∪ crossingEdges D B ∧
    crossingEdges D (A ∩ B) ∩ crossingEdges D (A ∪ B) = crossingEdges D A ∩ crossingEdges D B := by
  constructor
  · apply Subset.antisymm
    · exact union_subset crossingEdges_inter_subset crossingEdges_union_subset
    · rintro ⟨x,y⟩ (⟨edge,xa,ya⟩ | ⟨edge,xb,yb⟩)
      · by_cases yb : y ∈ B
        · have xb : x ∈ B := by
            by_contra xb
            exact noEdge ⟨xa,xb⟩ ⟨yb,ya⟩ edge
          exact Or.inl ⟨edge,⟨xa,xb⟩,fun hy => ya hy.1⟩
        · exact Or.inr ⟨edge,Or.inl xa,fun hy => hy.elim ya yb⟩
      · by_cases ya : y ∈ A
        · have xa : x ∈ A := by
            by_contra xa
            exact noEdge ⟨ya,yb⟩ ⟨xb,xa⟩ edge.symm
          exact Or.inl ⟨edge,⟨xa,xb⟩,fun hy => yb hy.2⟩
        · exact Or.inr ⟨edge,Or.inr xb,fun hy => hy.elim ya yb⟩
  · ext e
    simp only [crossingEdges,Set.mem_inter_iff,Set.mem_union,Set.mem_ofPred_eq]
    tauto

/-- For two minimum cuts oriented toward the same end, intersection and
union are minimum cuts. No edge joins the two opposite differences. -/
theorem FiniteCut.uncross_minimum [D.LocallyFinite]
    (aCut : FiniteCut D A) (bCut : FiniteCut D B) (sameEnd : FiniteDifference A B)
    (minA : ∀ U, FiniteCut D U → (crossingEdges D A).ncard ≤ (crossingEdges D U).ncard)
    (minB : ∀ U, FiniteCut D U → (crossingEdges D B).ncard ≤ (crossingEdges D U).ncard) :
    FiniteCut D (A ∩ B) ∧ FiniteCut D (A ∪ B) ∧
      (crossingEdges D (A ∩ B)).ncard = (crossingEdges D A).ncard ∧
      (crossingEdges D (A ∪ B)).ncard = (crossingEdges D B).ncard ∧
      ∀ ⦃x y : X⦄, x ∈ A \ B → y ∈ B \ A → ¬ D.Adj x y := by
  classical
  have intDiff : FiniteDifference A (A ∩ B) := sameEnd.subset (fun _ bad ab => bad
    ⟨fun az => ⟨az,ab.mp az⟩,fun h => h.1⟩)
  have unionDiff : FiniteDifference A (A ∪ B) := sameEnd.subset (fun _ bad ab => bad
    ⟨Or.inl,fun h => h.elim id ab.mpr⟩)
  have iCut := aCut.congr_finiteDifference intDiff
  have uCut := aCut.congr_finiteDifference unionDiff
  let E := (aCut.finite_crossingEdges.union bCut.finite_crossingEdges).toFinset
  let contribution (U : Set X) (e : X × X) : ℕ := if e ∈ crossingEdges D U then 1 else 0
  have count (U : Set X) (cut : FiniteCut D U)
      (small : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B) :
      (crossingEdges D U).ncard = ∑ e ∈ E, contribution U e := by
    have filter : E.filter (fun e => e ∈ crossingEdges D U) = cut.finite_crossingEdges.toFinset := by
      ext e
      simp only [Finset.mem_filter, E, Set.Finite.mem_toFinset]
      exact ⟨And.right,fun mem => ⟨small mem,mem⟩⟩
    rw [Set.ncard_eq_toFinset_card _ cut.finite_crossingEdges,← filter]
    simp only [Finset.card_filter,contribution]
  have term (e : X × X) : contribution (A ∩ B) e + contribution (A ∪ B) e ≤
      contribution A e + contribution B e := by
    rcases e with ⟨z,w⟩
    by_cases edge : D.Adj z w <;> by_cases za : z ∈ A <;> by_cases zb : z ∈ B <;>
      by_cases wa : w ∈ A <;> by_cases wb : w ∈ B <;>
      simp [contribution,crossingEdges,edge,za,zb,wa,wb]
  have bound := Finset.sum_le_sum (s := E) (fun e _ => term e)
  simp only [Finset.sum_add_distrib,← count _ iCut crossingEdges_inter_subset,
    ← count _ uCut crossingEdges_union_subset,← count _ aCut subset_union_left,
    ← count _ bCut subset_union_right] at bound
  have loI := minA _ iCut
  have loU := minB _ uCut
  refine ⟨iCut,uCut,by omega,by omega,?_⟩
  intro x y hx hy adj
  have strict : contribution (A ∩ B) (x,y) + contribution (A ∪ B) (x,y) <
      contribution A (x,y) + contribution B (x,y) := by
    simp [contribution,crossingEdges,adj,hx.1,hx.2,hy.1,hy.2]
  have included : (x,y) ∈ E := by
    simpa only [E, Set.Finite.mem_toFinset] using
      (show (x,y) ∈ crossingEdges D A ∪ crossingEdges D B from Or.inl ⟨adj,hx.1,hy.2⟩)
  have smaller := Finset.sum_lt_sum (s := E) (fun e _ => term e) ⟨(x,y),included,strict⟩
  simp only [Finset.sum_add_distrib,← count _ iCut crossingEdges_inter_subset,
    ← count _ uCut crossingEdges_union_subset,← count _ aCut subset_union_left,
    ← count _ bCut subset_union_right] at smaller
  exact smaller.not_ge (Nat.add_le_add loI loU)

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.uncross_minimum
#print axioms WellNestedWordProblem.GraphEnds.crossingEdges_union_inter_of_no_adj_between_differences
