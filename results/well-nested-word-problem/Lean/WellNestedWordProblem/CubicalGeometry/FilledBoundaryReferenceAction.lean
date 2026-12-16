import WellNestedWordProblem.CubicalGeometry.FilledBoundaryReferences
import WellNestedWordProblem.CubicalGeometry.EquivariantReferenceGerms

/-! The map from developed boundary components to their reference
germ sets is equivariant for the local descending type action. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "Bank" => (filledOrientedWallBank disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledBoundaryReferenceAction : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledBoundaryReferenceAction : MulAction Q W := filledWallAction disc K loops
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledBoundaryReferenceAction : MulAction Q E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledBoundaryReferenceAction : MulAction Q O := filledOrientedWallAction disc K loops

theorem filled_color_boundary_support_moves {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) {n : ℕ} (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    ∀ (g : Q) (b : FilledColorBoundary disc K loops P label paint j),
      filledColorBoundarySupport disc K loops P label paint j (g • b)=
      g • filledColorBoundarySupport disc K loops P label paint j b := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  intro g b
  let C := FilledColorBoundary disc K loops P label paint j
  let support := filledColorBoundarySupport disc K loops P label paint j
  have into (a : Q) (c : C) : a • support c⊆support (a • c) := by
    rintro _ ⟨_,⟨⟨p,inside,rfl⟩,bank⟩,rfl⟩
    have inRegion : a • p∈(a • c).val.1 := Set.smul_mem_smul_set inside
    have inBank : a • p.1∈Bank (a • c.val.2) := by
      rw [filled_wall_bank_moves]
      exact Set.smul_mem_smul_set bank
    exact ⟨⟨a • p,inRegion,rfl⟩,inBank⟩
  apply Set.Subset.antisymm ?_ (into g b)
  intro v inMove
  have pre := into g⁻¹ (g • b) (Set.smul_mem_smul_set inMove)
  have origin : g⁻¹ • v∈support b := by
    change g⁻¹ • v∈support (g⁻¹ • (g • b)) at pre
    rwa [inv_smul_smul] at pre
  exact ⟨g⁻¹ • v,origin,smul_inv_smul g v⟩

theorem filled_boundary_reference_moves [MulAction Q Z] {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (D : FilledPanelDynamics disc K loops P label paint)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (r : ℕ) (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (labels : ∀ (g : Q) w,label (g • w)=g • label w)
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (colours : ∀ (g : Q) (x : V×U) (e : E),Src e=x.1 →
      Same N (k+1) (paint (g • x.1,D.perm g x.1 x.2)) (fun z=>paint x (g⁻¹ • z))
        (label (Wall (g • e)))) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    letI := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
    ∀ (g : Q) (b : FilledColorBoundary disc K loops P label paint j),
      filledBoundaryReference disc K loops P label N k paint j (g • b)=
        g • filledBoundaryReference disc K loops P label N k paint j b := by
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledColorPanelAction disc K loops P label paint j D
  let _ := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
  intro g b
  let C := FilledColorBoundary disc K loops P label paint j
  let Panel := FilledColorPanel disc K loops P label paint j
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let S := filledColorBoundarySupport disc K loops P label paint j
  let ref := filledBoundaryReference disc K loops P label N k paint j
  let rep := filledPanelReference disc K loops P label N k paint j
  have independent (v : C) (q : Panel) (eq : key q=v) : ref v=rep q :=
    filled_panel_reference_eq_of_component disc K loops P label N k paint j geometry embed D.edgeGraph r near
      (fun {_ _}=>higher) (fun {_ _}=>matched) v.property.choose q ((Subtype.ext v.property.choose_spec).trans eq.symm)
  let p := b.property.choose
  have atB : key p=b := Subtype.ext b.property.choose_spec
  have moved : key (g • p)=g • b :=
    (Subtype.ext (filled_color_panel_key_moves disc K loops P label paint j D g p)).trans (congrArg (g • ·) atB)
  change ref (g • b)=g • ref b
  rw [independent (g • b) (g • p) moved,independent b p atB]
  have paintEq : Same N (k+1) (paint (g • p).val.2) (fun z=>paint p.val.2 (g⁻¹ • z))
      (label (Wall (g • p.val.1))) := colours g p.val.2 p.val.1 p.property.1
  let tokens := filledReferenceGerms disc K loops label N (k+1) (k+1)
  change tokens (g • p.val.1) (S (key (g • p))) (paint (g • p).val.2)=
    g • tokens p.val.1 (S (key p)) (paint p.val.2)
  rw [moved,atB]
  have sameSupport : S (g • b)=g • S b :=
    filled_color_boundary_support_moves disc K loops P label paint j D g b
  rw [sameSupport]
  exact (filled_reference_germs_same_type disc K loops label N (k+1) (k+1) rfl rfl paintEq).trans
    (filled_reference_germs_moves disc K loops geometry embed label N (k+1) (k+1) labels moves g
      p.val.1 (S b) (paint p.val.2)).symm

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_boundary_reference_moves
