import WellNestedWordProblem.RelativeSurfaceMaps.MaximumQuadraticComponents
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticSurfaceRealization
import WellNestedWordProblem.RelativeSurfaceMaps.RankOneMaximum

/-! The essential compact surface existence assertion for marked
free groups needed by the well-nested word-problem argument. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

theorem noncyclic_maximal_component_alternatives : NoncyclicMaximalComponentAlternatives := by
  intro I E finiteI finiteE decE w M positive reduced maximal c rank
  dsimp only
  intro _
  have live (j : I) : ¬ IsOfFinOrder (FreeGroup.mk (w j)) := by
    intro finite
    have eq := congrArg FreeGroup.toWord ((isOfFinOrder_iff_eq_one _).mp finite)
    rw [FreeGroup.toWord_mk,(reduced j).isReduced.reduce_eq] at eq
    exact (Nat.ne_of_gt (positive j)) (congrArg List.length eq)
  obtain ⟨F⟩ := M.noncyclic_component_quadratic positive c maximal reduced live rank
  exact Or.inl F.admissible

/-- The required compact surface maps exist for every noncyclic
finite-rank relatively freely indecomposable marked free group. -/
theorem nonempty_admissible_of_not_hasFreeSplitting : Existence :=
  existence_of_noncyclic_component_alternatives noncyclic_maximal_component_alternatives

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.nonempty_admissible_of_not_hasFreeSplitting
