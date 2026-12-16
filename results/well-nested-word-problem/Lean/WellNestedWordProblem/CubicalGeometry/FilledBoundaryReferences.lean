import WellNestedWordProblem.CubicalGeometry.ReferenceGermSets
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryComponents

/-! The reference germ set is independent of the panel used to
name a boundary component. The full descending type propagates
along the component in the same bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)

omit [K.Normal] in
def filledPanelReference {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (p : FilledColorPanel disc K loops P label paint j) :
    Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1)) :=
  filledReferenceGerms disc K loops label N (k+1) (k+1) p.val.1
    (filledColorBoundarySupport disc K loops P label paint j (colorBoundaryOfPanel disc K loops P label paint j p))
    (paint p.val.2)

omit [K.Normal] in
theorem filled_panel_reference_eq_of_component {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (edges : B.edge=(H).Adj)
    (r : ℕ) (near : ∀ e f,(filledWallProximity disc K loops r).Adj e f → label f∈N (label e))
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (p q : FilledColorPanel disc K loops P label paint j)
    (same : colorBoundaryOfPanel disc K loops P label paint j p=colorBoundaryOfPanel disc K loops P label paint j q) :
    filledPanelReference disc K loops P label N k paint j p=filledPanelReference disc K loops P label N k paint j q := by
  let ref := colorBoundaryOfPanel disc K loops P label paint j
  let support := filledColorBoundarySupport disc K loops P label paint j
  have orientation : Side p.val.1=Side q.val.1 := congrArg (fun b=>b.val.2.val) same
  have regions : (ref p).val.1=(ref q).val.1 := congrArg (fun b=>b.val.1) same
  have endSite : q.val.2∈(ref q).val.1 := ReflTransGen.refl
  have sameSite : q.val.2∈(ref p).val.1 := regions.symm ▸ endSite
  have start := filled_color_panel_missing disc K loops P label paint j p
  have stop : filledBankCrossingMissing disc K loops P p.val.1 q.val.2 :=
    ⟨q.val.1,q.property.1,orientation.symm,q.property.2.1⟩
  have typeAt := filled_boundary_label_type_preserved disc K loops geometry embed P edges r k label N near
    paint j (fun {_ _}=>higher) (fun {_ _}=>matched) sameSite start stop p.property.2.2
  have full := (CubicalGeometry.WallColoring.same_stabilizes_at_color_rank N k (paint p.val.2) (paint q.val.2)
    (label (Wall p.val.1)) (by rw [p.property.2.2]; exact Nat.le_of_lt_succ j.isLt)).mp typeAt
  exact filled_reference_germs_same_type disc K loops label N (k+1) (k+1) orientation
    (congrArg support same) full

omit [K.Normal] in
def filledBoundaryReference {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (b : FilledColorBoundary disc K loops P label paint j) :
    Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1)) :=
  filledPanelReference disc K loops P label N k paint j b.property.choose

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_panel_reference_eq_of_component
