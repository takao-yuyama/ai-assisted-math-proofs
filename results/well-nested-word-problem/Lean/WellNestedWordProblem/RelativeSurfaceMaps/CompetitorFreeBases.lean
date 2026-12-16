import WellNestedWordProblem.RelativeSurfaceMaps.CompetitorRelativeMaps
import WellNestedWordProblem.RelativeSurfaceMaps.RestrictLoopGroups
import WellNestedWordProblem.RelativeSurfaceMaps.RigidGroupPairImprovement
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeGraphFamilyCover

/-! The relative maps of an origami competitor in finite free
coordinates. The component ranks recover the full Euler defect. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (c : Cluster G.src G.dst)

noncomputable def componentRoot : (G.connectedPart c).V :=
  ⟨G.componentBase c, G.componentBase_lies c⟩

noncomputable def componentTree : Choice (G.connectedPart c).src (G.connectedPart c).dst :=
  (G.connectedPart_spanning c (G.componentRoot c)).choose

theorem component_tree_root : (G.componentTree c).tree.root = G.componentRoot c :=
  (G.connectedPart_spanning c (G.componentRoot c)).choose_spec

/-- A spanning tree on the actual connected part gives a free basis of
its loops in the original graph. -/
noncomputable def componentBasis : FreeGroup (NonTree (G.componentTree c)) ≃*
    G.loopGroup (G.componentBase c) :=
  ((G.connectedPart c).loopBasis (G.componentTree c) (G.component_tree_root c)).trans
    (G.restrictLoopEquiv _ (G.componentClosed c) (G.componentRoot c))

/-- The sum of the component ranks minus one is the physical edge
count minus the vertex count. -/
theorem componentBases_defect :
    let _ := Fintype.ofFinite (Cluster G.src G.dst)
    (∑ c : Cluster G.src G.dst, ((Nat.card (NonTree (G.componentTree c)) : ℤ) - 1)) =
      G.eulerDefect := by
  let _ := Fintype.ofFinite (Cluster G.src G.dst)
  have edges : (∑ c : Cluster G.src G.dst, Nat.card (G.connectedPart c).E') = Nat.card G.E' := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (owns G.src G.dst))
  have vertices : (∑ c : Cluster G.src G.dst, Nat.card (G.connectedPart c).V) = Nat.card G.V := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (component G.src G.dst))
  have piece (c : Cluster G.src G.dst) :
      (Nat.card (NonTree (G.componentTree c)) : ℤ) - 1 =
        (Nat.card (G.connectedPart c).E' : ℤ) - Nat.card (G.connectedPart c).V :=
    ((G.connectedPart c).eulerDefect_eq_basis_rank (G.componentTree c)).symm
  calc
    _ = ∑ c : Cluster G.src G.dst,
        ((Nat.card (G.connectedPart c).E' : ℤ) - Nat.card (G.connectedPart c).V) :=
      Finset.sum_congr rfl (fun c _ => piece c)
    _ = G.eulerDefect := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, edges, vertices, eulerDefect]

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps

variable {I E : Type} [Fintype I] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length)

abbrev ComponentAlphabet (c : M.Components) := NonTree (M.graph.componentTree c)

noncomputable def freeRim (c : M.Components) (j : M.Marks positive c) : FreeGroup (M.ComponentAlphabet c) :=
  (M.graph.componentBasis c).symm (M.graph.componentRim positive c j)

/-- The based map of a component, expressed over its physical
non-tree edges as a free alphabet. -/
noncomputable def componentFreeMap (c : M.Components) :
    Relative.Hom (fun i => FreeGroup.mk (w i)) (M.freeRim positive c) :=
  (M.componentMap positive c).onBasis (M.graph.componentBasis c).symm

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.componentBasis
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.componentBases_defect
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.componentFreeMap
