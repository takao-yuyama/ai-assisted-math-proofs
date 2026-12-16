import WellNestedWordProblem.CubicalGeometry.FilledChamberCombination
import WellNestedWordProblem.CubicalGeometry.RegularFactorModels
import WellNestedWordProblem.CubicalGeometry.FilledGlueRigidity

/-! Record the invariants of a partial gluing at a colour
threshold. One step lowers the threshold by one and retains
the virtually special chamber groups and the rigid cubes. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.CubicalGeometry.Gluing
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 4200000
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Wall" => (filledWallOfGerm disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledSheetLayers : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledSheetLayers : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledSheetLayers : MulAction Quo W := filledWallAction disc K loops

structure FilledSheetLayer [MulAction Quo Z] (B : Graded V) (label : W→Z) (N : Z→Finset Z) (k threshold : ℕ) where
  Sheet : Type
  finite : Finite Sheet
  inhabited : Nonempty Sheet
  matching : PartialChamberSheets B Sheet
  paint : (V×Sheet)→Z→Fin (k+1)
  dyn : FilledPanelDynamics disc K loops matching label paint
  proper : ∀ x a b,b∈N a → paint x a≠paint x b
  edgeLevel : ∀ {x y},matching.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
    threshold≤(paint x (label (Wall e))).val
  matched : ∀ {x y},matching.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
    Same N (k+1) (paint x) (paint y) (label (Wall e))
  total : ∀ (x : V×Sheet) (e : E),Src e=x.1 →
    threshold≤(paint x (label (Wall e))).val → ∃ s : Sheet,matching.liftedEdge x (Dst e,s)
  naturalTypes : ∀ (g : Quo) (x : V×Sheet) (e : E),Src e=x.1 →
    Same N (k+1) (paint (g • x.1,dyn.perm g x.1 x.2)) (fun z=>paint x (g⁻¹ • z)) (label (Wall (g • e)))
  balance : FilledFaceCounts disc K loops label N (k+1) (k+1) paint
  rigid : letI := filledPanelSiteAction disc K loops matching label paint dyn
    RigidLiftedCubes (Q:=Quo) Prod.fst matching.liftedEdge
  chamberModels : letI := filledPanelSiteAction disc K loops matching label paint dyn
    ∀ x : V×Sheet,VirtualFiniteSpecialModel (MulAction.stabilizer Quo (reachedSites matching.liftedEdge x))

theorem filled_sheet_layer_step [MulAction Quo Z] {B : Graded V} {k n : ℕ}
    (label : W→Z) (N : Z→Finset Z)
    (labels : ∀ (g : Quo) w,label (g • w)=g • label w)
    (moves : ∀ (g : Quo) a b,b∈N a ↔ g • b∈N (g • a))
    (L : LocalFamily seeds) (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (δ : ℕ) (hypGraph : Rips.FourPoint (filledMetric disc K loops) δ)
    (near : ∀ a b,(filledWallProximity disc K loops (4*δ)).Adj a b → label b∈N (label a))
    (fill : SpecialModelFilling) (combine : AlmostMalnormalTreeCombination) {T : Type} :
    letI := WNPlane.projectLaw Quo
    ∀ {ev : T→Quo} (m : MullerSchupp.CenterGeometry.Marking ev) (Δ : ℕ),Rips.FourPoint (wordDistance m) Δ →
      n<k+1 → FilledSheetLayer disc K loops B label N k (n+1) →
        Nonempty (FilledSheetLayer disc K loops B label N k n) := by
  let _ := WNPlane.projectLaw Quo
  intro ev m Δ hyp can prior
  let U := prior.Sheet
  let _ : Finite U := prior.finite
  let _ : Nonempty U := prior.inhabited
  let j : Fin (k+1) := ⟨n,can⟩
  let P := prior.matching
  let paint := prior.paint
  let D := prior.dyn
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := sheetRegionAction P.liftedEdge (fun h {_ _}=>D.preserves h)
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
  let S : FilledColorCut disc K loops P label N k paint j :=
    { geometry := geometry
      embed := embed
      edges := D.edgeGraph
      radius := 4*δ
      near := near
      proper := prior.proper
      higher := fun {_ _} h e atX atY=>prior.edgeLevel h e atX atY
      matched := fun {_ _}=>prior.matched
      totalHigher := prior.total }
  have priorSpecial (c : SheetRegions P.liftedEdge) : VirtualFiniteSpecialModel (MulAction.stabilizer Quo c) := by
    rw [filled_sheet_region_stabilizer disc K loops P label paint D,←c.property.choose_spec]
    exact prior.chamberModels c.property.choose
  obtain ⟨J,M,agrees⟩ := filled_boundary_covers_agree disc K loops P label N paint j S D labels moves
    prior.naturalTypes L images δ hypGraph rfl fill m Δ hyp priorSpecial
  obtain ⟨d,positive,F,exact_,A,natural⟩ := synchronized_filled_boundary_pairing disc K loops P label N paint j S D
    labels moves prior.naturalTypes prior.balance L J M agrees
  let _ : Nonempty (Fin d) := ⟨⟨0,positive⟩⟩
  let P' := P.withConstantFactor (Fin d)
  let paint' := filledFactorPaint disc K (R:=Fin d) paint
  let D' := filledFactorDynamics disc K loops P label paint D F
  let S' := filledFactorCut disc K loops (R:=Fin d) P label N paint j S
  let P'' := filledGlueColor disc K loops S' A
  let paint'' := filledFactorPaint disc K (R:=Bool) paint'
  let D'' := filledGlueDynamics disc K loops S' A D' natural
  let _ := filledPanelSiteAction disc K loops P' label paint' D'
  let _ := filledPanelSiteAction disc K loops P'' label paint'' D''
  have newSpecial := filled_regular_factor_chamber_models disc K loops P label paint D F J exact_ priorSpecial
  have dataRigidity := filled_glue_color_rigid disc K loops S' A D' natural
    (filled_factor_cube_rigid disc K loops P label paint D F prior.rigid)
  refine ⟨{
    Sheet := (U×Fin d)×Bool
    finite := inferInstance
    inhabited := inferInstance
    matching := P''
    paint := paint''
    dyn := D''
    proper := fun x=>prior.proper (oldFilledSite disc K (oldFilledSite disc K x))
    edgeLevel := fun {_ _} h e s t=>(filled_glue_color_reads disc K loops S' A h e s t).1
    matched := fun {_ _} h e s t=>(filled_glue_color_reads disc K loops S' A h e s t).2
    total := fun x e s le=>filled_glue_color_total disc K loops S' A x e s le
    naturalTypes := fun g x e s=>prior.naturalTypes g (oldFilledSite disc K (oldFilledSite disc K x)) e s
    balance := filled_factor_face_counts disc K loops label N (k+1) paint'
      (filled_factor_face_counts disc K loops label N (k+1) paint prior.balance)
    rigid := dataRigidity
    chamberModels := filled_glue_preserves_chamber_models disc K loops S' A D' natural L images
      δ hypGraph rfl combine m Δ hyp newSpecial }⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_sheet_layer_step
