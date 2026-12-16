import WellNestedWordProblem.CubicalGeometry.FilledSheetEndpoints
import WellNestedWordProblem.CubicalGeometry.FilledWallColorQuotient
import WellNestedWordProblem.CubicalGeometry.FilledGraphHyperbolicity
import WellNestedWordProblem.CubicalGeometry.CompletedSheetModels

/-! An invariant proper colour law and virtually special
chamber combination suffice for finite detection. When the
actual wall groups are virtually special, the law supplied
by the further quotient is pulled back to the filled group. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.CubicalGeometry.OrbitActions
open WellNestedWordProblem.Geometry MeasureTheory
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3900000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledColourDetection : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledColourDetection : MulAction Quo W := filledWallAction disc K loops

theorem filled_color_law_gives_cover_and_model {Z : Type} [Countable Z] [MulAction Quo Z] {k : ℕ}
    (label : W→Z) (N : Z→Finset Z)
    (labels : ∀ (g : Quo) w,label (g • w)=g • label w)
    (moves : ∀ (g : Quo) a b,b∈N a ↔ g • b∈N (g • a))
    (L : LocalFamily seeds) (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (δ : ℕ) (hypGraph : Rips.FourPoint (filledMetric disc K loops) δ)
    (near : ∀ a b,(filledWallProximity disc K loops (4*δ)).Adj a b → label b∈N (label a))
    (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (invariant : ∀ g : Quo,μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ)
    (proper : ∀ᵐ c ∂μ.toMeasure,∀ a b,b∈N a → c a≠c b)
    (fill : SpecialModelFilling) (combine : AlmostMalnormalTreeCombination) {T : Type} :
    letI := WNPlane.projectLaw Quo
    ∀ {ev : T→Quo} (m : MullerSchupp.CenterGeometry.Marking ev) (Δ : ℕ),Rips.FourPoint (wordDistance m) Δ →
    (∃ J : FiniteIndexNormalSubgroup Quo,∀ c : Finset (Orientation seeds),Good c →
      ∀ a∈(stabilizer c).map (QuotientGroup.mk' K),a∈J → a=1) ∧ VirtualFiniteSpecialModel Quo := by
  let _ := WNPlane.projectLaw Quo
  intro ev m Δ hyp
  let o := filledVertex disc K ⟨principal seeds 1,SimpleGraph.Reachable.rfl⟩
  let B := filledGrading disc K geometry embed loops o
  have edges : B.edge=(H).Adj := rfl
  have initial : Nonempty (FilledSheetLayer disc K loops B label N k (k+1)) :=
    filled_sheet_initial_layer disc K loops label N labels moves L geometry embed images edges μ invariant proper
  have finish : Nonempty (FilledSheetLayer disc K loops B label N k 0) := by
    refine Nat.decreasingInduction (motive := fun n _=>Nonempty (FilledSheetLayer disc K loops B label N k n))
      (fun n lt data=>?_ ) initial (Nat.zero_le _)
    obtain ⟨data⟩ := data
    exact filled_sheet_layer_step disc K loops label N labels moves L geometry embed images δ hypGraph near
      fill combine m Δ hyp lt data
  obtain ⟨last⟩ := finish
  exact ⟨filled_sheet_final_layer_detection disc K loops label N embed o
    (fun _ h=>filled_depth_zero disc K geometry embed loops o h) last,
    filled_complete_layer_virtual_special disc K loops label N last⟩

theorem filled_special_wall_groups_give_cover_and_model
    (fill : SpecialModelFilling) (combine : AlmostMalnormalTreeCombination)
    (L : LocalFamily seeds) (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    {T : Type} :
    letI := WNPlane.projectLaw Quo
    ∀ {ev : T→Quo} (m : MullerSchupp.CenterGeometry.Marking ev) (Δ : ℕ),Rips.FourPoint (wordDistance m) Δ →
    (∀ w : W,VirtualFiniteSpecialModel (MulAction.stabilizer Quo w)) →
    (∃ J : FiniteIndexNormalSubgroup Quo,∀ c : Finset (Orientation seeds),Good c →
      ∀ a∈(stabilizer c).map (QuotientGroup.mk' K),a∈J → a=1) ∧ VirtualFiniteSpecialModel Quo := by
  let _ := WNPlane.projectLaw Quo
  intro ev m Δ hyp special
  obtain ⟨δ,hypGraph⟩ := filled_graph_hyperbolic disc K loops L images (wordDistance m) Δ hyp
    (OrdinaryHyperbolicity.geodesic m) (MullerSchupp.CenterGeometry.dist_translate m.norm) (marked_unit_ball_finite m)
  obtain ⟨A,law,result⟩ := filled_wall_color_quotient_neighborhoods disc K loops fill geometry embed L images
    (4*δ) ∅ m Δ hyp special
  let _ := law
  obtain ⟨π,sur,_,_,_,_,_,N,_,near,natural,k,μ,invariant,proper⟩ := result
  let Z := Orbit π.ker W
  let _ : MulAction A Z := WellNestedWordProblem.CubicalGeometry.OrbitActions.induced (X:=W) π sur
  let _ : MulAction Quo Z := MulAction.compHom Z π
  let _ : Countable W := filled_walls_countable disc K loops images L geometry embed
  let _ : Countable Z := Function.Surjective.countable (f:=(WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.vertex π.ker : W→Z)) Quotient.mk_surjective
  let label (w : W) : Z := WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.vertex π.ker w
  have labels (g : Quo) (w : W) : label (g • w)=g • label w :=
    (WellNestedWordProblem.CubicalGeometry.OrbitActions.move π sur g w).symm
  have moves (g : Quo) (a b : Z) : b∈N a ↔ g • b∈N (g • a) := (natural (π g) a b).symm
  have stays (g : Quo) : μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ := by
    have eq : (MulAction.toPerm g : Equiv.Perm Z)=MulAction.toPerm (π g) := Equiv.ext (fun _=>rfl)
    rw [eq]
    exact invariant (π g)
  exact filled_color_law_gives_cover_and_model disc K loops label N labels moves L geometry embed images δ hypGraph
    near μ stays proper fill combine m Δ hyp

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_color_law_gives_cover_and_model
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_special_wall_groups_give_cover_and_model
