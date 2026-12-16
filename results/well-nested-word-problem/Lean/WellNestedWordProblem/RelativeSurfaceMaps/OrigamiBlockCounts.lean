import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiBlockIncidences

/-! Boundary and Euler coefficients from the actual origami blocks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon
open scoped BigOperators

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

theorem sum_block_germs (global : A.Global) [Fintype A.VertexComponent] :
    (∑ c : A.VertexComponent, Nat.card (A.blockEdgeIncidence global c).Component) =
      Nat.card A.EdgeComponent := by
  let : Finite A.EdgeComponent := Finite.of_surjective _ A.edgeComponent_surjective
  calc
    _ = ∑ c : A.VertexComponent, Nat.card {e : A.EdgeComponent // A.quotientOrigin global e = c} := by
      apply Finset.sum_congr rfl
      intro c _
      exact Nat.card_congr (A.blockEdgeComponents global c)
    _ = Nat.card (Σ c : A.VertexComponent, {e : A.EdgeComponent // A.quotientOrigin global e = c}) :=
      Nat.card_sigma.symm
    _ = Nat.card A.EdgeComponent := Nat.card_congr (Equiv.sigmaFiberEquiv (A.quotientOrigin global))

/-- Summing the number of quotient germs minus two over the blocks
gives twice the negative Euler characteristic of the source. -/
theorem sum_block_euler (essential : A.Essential) (separated : A.SeparatesVisits)
    [Fintype A.VertexComponent] :
    (∑ c : A.VertexComponent,
      ((Nat.card (A.blockEdgeIncidence (A.global_of_local essential.local_consistency) c).Component : ℤ) - 2))
      = 2 * H.eulerDefect := by
  let global := A.global_of_local essential.local_consistency
  have unchanged := A.quotient_eulerDefect essential separated
  change (Nat.card A.PositiveEdge : ℤ) - Nat.card A.VertexComponent = H.eulerDefect at unchanged
  have edges : (Nat.card A.EdgeComponent : ℤ) = Nat.card A.PositiveEdge + Nat.card A.PositiveEdge :=
    by exact_mod_cast A.card_edgeComponents
  have localCounts : (∑ c : A.VertexComponent, (Nat.card (A.blockEdgeIncidence global c).Component : ℤ)) =
      (Nat.card A.EdgeComponent : ℤ) := by
    exact_mod_cast A.sum_block_germs global
  change (∑ c : A.VertexComponent,
    ((Nat.card (A.blockEdgeIncidence global c).Component : ℤ) - 2)) = _
  rw [Finset.sum_sub_distrib, localCounts, edges, ← unchanged]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  omega

section Phases

variable [Fintype I]

/-- Each occupied phase occurs once in the block of a quotient vertex. -/
noncomputable def blockPhases (global : A.Global) (separated : A.SeparatesVisits) (c : A.VertexComponent) :
    Finset (Tag w) := (A.quotient global separated).used c

open scoped Classical in
theorem sum_block_phase (global : A.Global) (separated : A.SeparatesVisits) (t : Tag w) [Fintype A.VertexComponent] :
    (∑ c : A.VertexComponent, if t ∈ A.blockPhases global separated c then (1 : ℕ) else 0) =
      Nat.card {v : H.V // t ∈ H.used v} := by
  classical
  let used : Finset A.VertexComponent := Finset.univ.filter (fun c => t ∈ A.blockPhases global separated c)
  let sources : {c : A.VertexComponent // t ∈ A.blockPhases global separated c} ≃ used :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by simp [used])
  calc
    _ = used.card := Finset.sum_boole _ _
    _ = Nat.card (↑used : Type) := (Nat.card_eq_fintype_card.trans (Fintype.card_coe used)).symm
    _ = _ := (Nat.card_congr sources).symm.trans (A.quotient_phase_count global separated t)

end Phases
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.sum_block_euler
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.sum_block_phase
