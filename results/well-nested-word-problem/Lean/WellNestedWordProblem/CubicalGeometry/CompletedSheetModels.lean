import WellNestedWordProblem.CubicalGeometry.FilledSheetLayers
import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings

/-! A complete sheet chamber has a site over each base vertex.
There are finitely many such chambers, so a virtually special
chamber stabilizer gives virtual specialness of the action group. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1900000
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "W" => (FilledWall disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeCompletedSheetModels : MulAction Quo V := filledOrbitGroupAction disc K

theorem filled_complete_layer_virtual_special [MulAction Quo Z] {B : Graded V} {k : ℕ}
    (label : W→Z) (N : Z→Finset Z) (layer : FilledSheetLayer disc K loops B label N k 0) :
    VirtualFiniteSpecialModel Quo := by
  let U := layer.Sheet
  let _ : Finite U := layer.finite
  let _ : Nonempty U := layer.inhabited
  let P := layer.matching
  let D := layer.dyn
  let _ := filledPanelSiteAction disc K loops P label layer.paint D
  let _ := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
  let o := filledVertex disc K ⟨principal seeds 1,SimpleGraph.Reachable.rfl⟩
  have each {x y : V} (step : (H).Adj x y) (s : U) : ∃ t,P.liftedEdge (x,s) (y,t) := by
    obtain ⟨e,readX,readY⟩ := filled_adjacency_has_germ disc K step
    obtain ⟨t,path⟩ := layer.total (x,s) e readX (Nat.zero_le _)
    rw [readY] at path
    exact ⟨t,path⟩
  have reaches {x y : V} (path : (H).Walk x y) (s : U) :
      ∃ t,ReflTransGen P.liftedEdge (x,s) (y,t) := by
    induction path generalizing s with
    | nil => exact ⟨s,.refl⟩
    | cons e _ ih =>
      obtain ⟨a,first⟩ := each e s
      obtain ⟨b,tail⟩ := ih a
      exact ⟨b,ReflTransGen.head first tail⟩
  let _ : Finite (SheetRegions P.liftedEdge) := by
    refine Finite.of_surjective (fun s : U=>sheetRegion P.liftedEdge (o,s)) ?_
    intro c
    obtain ⟨x,read⟩ := c.property
    obtain ⟨s,p⟩ := reaches ((filled_orbit_graph_connected disc K loops) x.1 o).some x.2
    have path : ReflTransGen P.liftedEdge x (o,s) := p
    exact ⟨s,Subtype.ext ((reached_sites_eq_of_reach P.liftedEdge (fun {_ _}=>P.lifted_edge_symm) path).symm.trans read)⟩
  let s : U := Classical.choice inferInstance
  let c := sheetRegion P.liftedEdge (o,s)
  let A := MulAction.stabilizer Quo c
  let _ : A.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Quo c))
  refine virtual_model_of_finite_index A ?_
  change VirtualFiniteSpecialModel (MulAction.stabilizer Quo c)
  rw [filled_sheet_region_stabilizer disc K loops P label layer.paint D]
  exact layer.chamberModels (o,s)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_complete_layer_virtual_special
