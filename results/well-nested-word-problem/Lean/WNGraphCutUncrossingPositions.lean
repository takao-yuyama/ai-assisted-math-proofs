import WNGraphMinimumCutUncrossing

/-! An endpoint in the common part of two directed cuts is sorted from
the inside vertex towards the outside vertex. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X R : Type} {D : SimpleGraph X} {A B U : Set X}

noncomputable def mergeCutPositions
    (positionsA : crossingEdges D A → R) (positionsB : crossingEdges D B → R)
    (both : R → R → R) (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B) :
    crossingEdges D U → R := by
  classical
  exact fun e =>
    if a : e.val ∈ crossingEdges D A then
      if b : e.val ∈ crossingEdges D B then both (positionsA ⟨e.val,a⟩) (positionsB ⟨e.val,b⟩)
      else positionsA ⟨e.val,a⟩
    else positionsB ⟨e.val,(included e.property).resolve_left a⟩

theorem mergeCutPositions_left
    (positionsA : crossingEdges D A → R) (positionsB : crossingEdges D B → R)
    (both : R → R → R) (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B)
    (e : crossingEdges D U) (a : e.val ∈ crossingEdges D A) (b : e.val ∉ crossingEdges D B) :
    mergeCutPositions positionsA positionsB both included e = positionsA ⟨e.val,a⟩ := by
  simp [mergeCutPositions,a,b]

theorem mergeCutPositions_right
    (positionsA : crossingEdges D A → R) (positionsB : crossingEdges D B → R)
    (both : R → R → R) (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B)
    (e : crossingEdges D U) (a : e.val ∉ crossingEdges D A) (b : e.val ∈ crossingEdges D B) :
    mergeCutPositions positionsA positionsB both included e = positionsB ⟨e.val,b⟩ := by
  simp [mergeCutPositions,a]

theorem mergeCutPositions_both
    (positionsA : crossingEdges D A → R) (positionsB : crossingEdges D B → R)
    (both : R → R → R) (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B)
    (e : crossingEdges D U) (a : e.val ∈ crossingEdges D A) (b : e.val ∈ crossingEdges D B) :
    mergeCutPositions positionsA positionsB both included e =
      both (positionsA ⟨e.val,a⟩) (positionsB ⟨e.val,b⟩) := by
  simp [mergeCutPositions,a,b]

/-- Keep the only endpoint available on an edge, or use the first
endpoint along the edge when both original cuts cross it. -/
noncomputable def intersectionPositions [Min R]
    (positionsA : crossingEdges D A → R) (positionsB : crossingEdges D B → R) :
    crossingEdges D (A ∩ B) → R :=
  mergeCutPositions positionsA positionsB min crossingEdges_inter_subset

/-- Keep the only endpoint available on an edge, or use the last
endpoint along the edge when both original cuts cross it. -/
noncomputable def unionPositions [Max R]
    (positionsA : crossingEdges D A → R) (positionsB : crossingEdges D B → R) :
    crossingEdges D (A ∪ B) → R :=
  mergeCutPositions positionsA positionsB max crossingEdges_union_subset

/-- The two colourings are comparable on each clique once the
opposite differences have no edge between them. -/
theorem comparable_on_clique_of_no_adj_between_differences {F : Set X} (clique : F.Pairwise D.Adj)
    (noEdge : ∀ ⦃x y : X⦄, x ∈ A \ B → y ∈ B \ A → ¬ D.Adj x y) :
    F ∩ A ⊆ B ∨ F ∩ B ⊆ A := by
  classical
  by_cases included : F ∩ A ⊆ B
  · exact Or.inl included
  · change ¬ ∀ x ∈ F ∩ A, x ∈ B at included
    push Not at included
    obtain ⟨x,⟨inside,xa⟩,xb⟩ := included
    right
    rintro y ⟨hy,yb⟩
    by_contra ya
    have different : x ≠ y := fun equal => xb (equal ▸ yb)
    exact noEdge ⟨xa,xb⟩ ⟨yb,ya⟩ (clique inside hy different)

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.mergeCutPositions_both
#print axioms WellNestedWordProblem.GraphEnds.comparable_on_clique_of_no_adj_between_differences
