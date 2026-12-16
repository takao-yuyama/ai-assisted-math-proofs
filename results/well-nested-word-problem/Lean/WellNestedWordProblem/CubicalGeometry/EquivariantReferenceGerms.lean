import WellNestedWordProblem.CubicalGeometry.ReferenceGermSets

/-! The action transports reference boundary germs, including the
reverse germ of every crossing, and pulls their colour type back
along the induced label symmetry. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.WallColoring
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeEquivariantReferenceGerms : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeEquivariantReferenceGerms : MulAction Q E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeEquivariantReferenceGerms : MulAction Q W := filledWallAction disc K loops

include loops in
theorem filled_reverse_germ_moves (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (g : Q) (e : E) : Rev (g • e)=g • Rev e := by
  apply filled_germs_same_endpoints disc K geometry embed loops
  · rw [filled_germ_reverse_source,filled_germ_target_moves,filled_germ_source_moves,filled_germ_reverse_source]
  · rw [filled_germ_reverse_target,filled_germ_source_moves,filled_germ_target_moves,filled_germ_reverse_target]

@[instance_reducible] def filledGermTypeAction [MulAction Q Z]
    (label : W→Z) (N : Z→Finset Z) (k n : ℕ)
    (labels : ∀ (g : Q) w,label (g • w)=g • label w)
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a)) :
    MulAction Q (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N k n) :=
  CubicalGeometry.WallColoring.coloredGermAction (filledGermColorLabel disc K loops label) N k n
    (fun g e=>by change label (Wall (g • e))=g • label (Wall e); rw [filled_wall_of_germ_moves,labels]) moves

theorem filled_reference_germs_moves [MulAction Q Z]
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (label : W→Z) (N : Z→Finset Z) (k n : ℕ)
    (labels : ∀ (g : Q) w,label (g • w)=g • label w)
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (g : Q) (f : E) (A : Set V) (c : Z→Fin n) :
    letI := filledGermTypeAction disc K loops label N k n labels moves
    g • filledReferenceGerms disc K loops label N k n f A c=
      filledReferenceGerms disc K loops label N k n (g • f) (g • A) (fun z=>c (g⁻¹ • z)) := by
  let _ := filledGermTypeAction disc K loops label N k n labels moves
  let token := CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n
  let ref := filledReferenceGerms disc K loops label N k n
  have carries (a : Q) (e : E) (D : Set V) (paint : Z→Fin n) :
      a • ref e D paint⊆ref (a • e) (a • D) (fun z=>paint (a⁻¹ • z)) := by
    rintro _ ⟨_,⟨w,inside,edge,read|read⟩,rfl⟩
    · have first : Src (a • w)∈a • D := by rw [filled_germ_source_moves]; exact Set.smul_mem_smul_set inside
      have side : Side (a • w)=Side (a • e) := by rw [filled_directed_side_moves,filled_directed_side_moves,edge]
      exact ⟨a • w,first,side,.inl (congrArg (a • ·) read)⟩
    · have first : Src (a • w)∈a • D := by rw [filled_germ_source_moves]; exact Set.smul_mem_smul_set inside
      have side : Side (a • w)=Side (a • e) := by rw [filled_directed_side_moves,filled_directed_side_moves,edge]
      refine ⟨a • w,first,side,.inr ?_⟩
      change _=token (Rev (a • w)) (fun z=>paint (a⁻¹ • z))
      rw [filled_reverse_germ_moves disc K loops geometry embed]
      exact congrArg (a • ·) read
  apply Set.Subset.antisymm (carries g f A c)
  intro t inside
  have back := carries g⁻¹ (g • f) (g • A) (fun z=>c (g⁻¹ • z))
  have paintBack : (fun z=>c (g⁻¹ • ((g⁻¹)⁻¹ • z)))=c := by
    funext z
    rw [inv_inv,inv_smul_smul]
  rw [inv_smul_smul,inv_smul_smul,paintBack] at back
  exact ⟨g⁻¹ • t,back (Set.smul_mem_smul_set inside),smul_inv_smul g t⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_germs_moves
