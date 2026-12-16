import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCircuitHom
import WellNestedWordProblem.RelativeSurfaceMaps.BlockMaximumMarking

/-! Actual based relative maps for the components of an origami
competitor, with the original common boundary degree. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (H : PeripheralGraph w)
variable (positive : ∀ i, 0 < (w i).length)

abbrev ComponentCircuits (c : Cluster H.src H.dst) :=
  {j : H.FirstCircuits positive // component H.src H.dst (H.vertex (H.circuitStart positive j).val) = c}

variable (c : Cluster H.src H.dst)

noncomputable def componentBase : H.V := c.nonempty_supp.choose

theorem componentBase_lies : component H.src H.dst (H.componentBase c) = c :=
  c.nonempty_supp.choose_spec

private theorem component_stem_exists (j : H.ComponentCircuits positive c) :
    ∃ p, Trace H.src H.dst (H.componentBase c) p (H.vertex (H.circuitStart positive j.val).val) :=
  trace_of_reachable H.src H.dst
    (SimpleGraph.ConnectedComponent.exact ((H.componentBase_lies c).trans j.property.symm))

noncomputable def componentStem (j : H.ComponentCircuits positive c) : Word H.E' :=
  (H.component_stem_exists positive c j).choose

theorem component_stem (j : H.ComponentCircuits positive c) :
    Trace H.src H.dst (H.componentBase c) (H.componentStem positive c j)
      (H.vertex (H.circuitStart positive j.val).val) :=
  (H.component_stem_exists positive c j).choose_spec

noncomputable def componentRim (j : H.ComponentCircuits positive c) : H.loopGroup (H.componentBase c) :=
  basedRim positive (H.componentBase c) j.val (H.component_stem positive c j)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.RelativeSurfaceMaps
open scoped BigOperators

variable {I E : Type} [Fintype I] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length)

abbrev Components := Cluster M.graph.src M.graph.dst

abbrev Marks (c : M.Components) := M.graph.ComponentCircuits positive c

/-- The relative map for this component, obtained by reading the labels
of its physical loops and all its actual peripheral circuits. -/
noncomputable def componentMap (c : M.Components) :
    Relative.Hom (fun i => FreeGroup.mk (w i)) (M.graph.componentRim positive c) :=
  let A := M.origami
  let P := A.projection (A.global_of_local M.essential.local_consistency) M.separated
  P.relativeHom positive (M.graph.componentBase c) M.folded
    (A.quotient_loopMap_injective M.essential M.separated _)
    Subtype.val (M.graph.componentStem positive c) (M.graph.component_stem positive c)
    Subtype.val_injective

theorem componentMap_hom (c : M.Components) :
    (M.componentMap positive c).hom = M.labeledLoops (M.graph.componentBase c) := rfl

private noncomputable def allMarks : (Σ c : M.Components, M.Marks positive c) ≃ M.graph.FirstCircuits positive :=
  Equiv.sigmaFiberEquiv _

private def marksAt (i : I) : {j : M.graph.FirstCircuits positive // j.1 = i} ≃
    Cycles (M.graph.lap i (positive i)) where
  toFun j := j.property ▸ j.val.2
  invFun c := ⟨⟨i,c⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,c⟩,h⟩
    change j = i at h
    subst j
    rfl
  right_inv _ := rfl

/-- Summing over all components gives the specified boundary degree,
including any components whose based loop group has rank one. -/
theorem componentMaps_degree (i : I) :
    let _ := Fintype.ofFinite (M.Components)
    let _ (c : M.Components) := Fintype.ofFinite (M.Marks positive c)
    total (fun j : Σ c : M.Components, M.Marks positive c => (M.componentMap positive j.1).port j.2)
      (fun j => (M.componentMap positive j.1).degree j.2) i = M.degree := by
  classical
  let _ := Fintype.ofFinite (M.Components)
  let _ (c : M.Components) := Fintype.ofFinite (M.Marks positive c)
  let _ := Fintype.ofFinite (Cycles (M.graph.lap i (positive i)))
  let port (j : Σ c : M.Components, M.Marks positive c) := (M.allMarks positive j).1
  change total port (fun j => M.graph.circuitDegree positive (M.allMarks positive j)) i = M.degree
  let marks : Ends port i ≃ Cycles (M.graph.lap i (positive i)) :=
    ((M.allMarks positive).subtypeEquiv (fun _ => Iff.rfl)).trans (M.marksAt positive i)
  rw [sum_over]
  calc
    _ = ∑ c : Cycles (M.graph.lap i (positive i)), M.graph.circuitDegree positive ⟨i,c⟩ :=
      Fintype.sum_equiv marks _ _ (by
        rintro ⟨⟨d,⟨⟨j,c⟩,here⟩⟩,hp⟩
        change j = i at hp
        subst j
        rfl)
    _ = M.degree :=
      (M.graph.circuit_census_vertices positive i ⟨0,positive i⟩).trans (M.uniform ⟨i,⟨0,positive i⟩⟩)

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.componentRim
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.componentMap
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.componentMap_hom
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.componentMaps_degree
