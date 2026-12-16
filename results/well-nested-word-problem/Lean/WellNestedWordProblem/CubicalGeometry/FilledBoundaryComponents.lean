import WellNestedWordProblem.CubicalGeometry.FilledBoundaryPanels
import WellNestedWordProblem.CubicalGeometry.FilledCoorientations

/-! A boundary component is determined by its lifted chamber
and its physical oriented wall. The key retains the chamber
when projected to the ambient vertex graph. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Bank" => (filledOrientedWallBank disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledBoundaryComponents : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledBoundaryComponents : MulAction Q E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledBoundaryComponents : MulAction Q O := filledOrientedWallAction disc K loops

def filledColorPanelKey {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (p : FilledColorPanel disc K loops P label paint j) : Set (V×U) × O :=
  (reachedSites P.liftedEdge p.val.2,Oriented p.val.1)

abbrev FilledColorBoundary {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n) : Type :=
  Set.range (filledColorPanelKey disc K loops P label paint j)

def colorBoundaryOfPanel {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (p : FilledColorPanel disc K loops P label paint j) : FilledColorBoundary disc K loops P label paint j :=
  ⟨filledColorPanelKey disc K loops P label paint j p,⟨p,rfl⟩⟩

def filledColorBoundarySupport {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (b : FilledColorBoundary disc K loops P label paint j) : Set V :=
  Prod.fst '' b.val.1 ∩ Bank b.val.2

theorem filled_color_panel_key_moves {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := filledColorPanelAction disc K loops P label paint j D
    ∀ (g : Q) (p : FilledColorPanel disc K loops P label paint j),
      filledColorPanelKey disc K loops P label paint j (g • p)=g • filledColorPanelKey disc K loops P label paint j p := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorPanelAction disc K loops P label paint j D
  intro g p
  exact Prod.ext (reached_sites_move P.liftedEdge (fun h {_ _}=>D.preserves h) g p.val.2)
    (oriented_wall_of_filled_germ_moves disc K loops g p.val.1)

@[instance_reducible] def filledColorBoundaryAction {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) :
    MulAction Q (FilledColorBoundary disc K loops P label paint j) :=
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorPanelAction disc K loops P label paint j D
  { smul := fun g b=>⟨g • b.val,by
      obtain ⟨p,read⟩ := b.property
      exact ⟨g • p,(filled_color_panel_key_moves disc K loops P label paint j D g p).trans
        (congrArg (g • ·) read)⟩⟩,
    one_smul := fun b=>Subtype.ext (one_smul Q b.val),
    mul_smul := fun g h b=>Subtype.ext (mul_smul g h b.val) }

theorem filled_color_boundaries_have_orbit_bank [Finite U] {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) (L : LocalFamily seeds) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    HasOrbitBank (⊤ : Subgroup Q) (Set.univ : Set (FilledColorBoundary disc K loops P label paint j)) := by
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledColorPanelAction disc K loops P label paint j D
  have bank := filled_color_panels_have_orbit_bank disc K loops P label paint j D L
  have out := equivariant_image_orbit_bank bank (colorBoundaryOfPanel disc K loops P label paint j)
    (fun g p=>Subtype.ext (filled_color_panel_key_moves disc K loops P label paint j D g p))
  rw [Set.image_univ] at out
  have onto : Function.Surjective (colorBoundaryOfPanel disc K loops P label paint j) := by
    intro b
    obtain ⟨p,read⟩ := b.property
    exact ⟨p,Subtype.ext read⟩
  rwa [onto.range_eq] at out

theorem filled_color_boundary_family_has_orbit_bank [Finite U] {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) (L : LocalFamily seeds) (c : Set (V×U)) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := filledColorBoundaryAction disc K loops P label paint j D
    HasOrbitBank (MulAction.stabilizer Q c) {b : FilledColorBoundary disc K loops P label paint j | b.val.1=c} := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  exact MalnormalSpecialQuotients.equivariant_fiber_orbit_bank
    (filled_color_boundaries_have_orbit_bank disc K loops P label paint j D L) (fun b=>b.val.1) (fun _ _=>rfl) c

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_color_boundary_family_has_orbit_bank
