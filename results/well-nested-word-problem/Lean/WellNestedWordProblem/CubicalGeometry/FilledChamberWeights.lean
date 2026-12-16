import WellNestedWordProblem.CubicalGeometry.FilledWallProximity
import WellNestedWordProblem.CubicalGeometry.WallFaceGluing

/-! The initial chamber observations record the descending type of
each incident wall at an actual filled vertex. Integer weights from
one proper colouring law give a common positive degree and keep all
equalities of the event masses of those observations. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.WallColoring MeasureTheory Classical
open scoped BigOperators
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal]
variable (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (L : LocalFamily seeds)
variable (images : ∀ c : Finset (Orientation seeds),Good c →
  Finite ((stabilizer c).map (QuotientGroup.mk' K)))

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Support" => (filledWallSupport disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledChamberWeights : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledChamberWeights : MulAction Q W := filledWallAction disc K loops
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledChamberWeights : MulAction Q (FilledOrbitGerm disc K) := filledGermGroupAction disc K

def filledIncidentWallLabels (label : W→Z) (x : V) : Finset Z := by
  classical
  exact (filled_walls_through_vertex_finite disc K loops geometry embed L images x).toFinset.image label

theorem filled_incident_wall_label_iff (label : W→Z) {x : V} {z : Z} :
    z∈filledIncidentWallLabels disc K loops geometry embed L images label x ↔
      ∃ e : FilledOrbitGerm disc K,Src e=x ∧ label (Wall e)=z := by
  classical
  let F := filled_walls_through_vertex_finite disc K loops geometry embed L images x
  change z∈F.toFinset.image label ↔ _
  constructor
  · intro hit
    obtain ⟨w,has,labelOf⟩ := Finset.mem_image.mp hit
    obtain ⟨e,atX,matchesWall⟩ :=
      (filled_wall_support_has_crossing_germ disc K loops w x).mp (F.mem_toFinset.mp has)
    exact ⟨e,atX,(congrArg label matchesWall).trans labelOf⟩
  · rintro ⟨e,atX,rfl⟩
    exact Finset.mem_image_of_mem _ (F.mem_toFinset.mpr
      ((filled_wall_support_has_crossing_germ disc K loops (Wall e) x).mpr ⟨e,atX,rfl⟩))

theorem filled_incident_wall_labels_move [MulAction Q Z] (label : W→Z)
    (equivariant : ∀ q : Q,∀ w : W,label (q • w)=q • label w)
    (q : Q) (x : V) :
    let _ : DecidableEq Z := Classical.decEq Z
    (filledIncidentWallLabels disc K loops geometry embed L images label x).image (MulAction.toPerm q) =
      filledIncidentWallLabels disc K loops geometry embed L images label (q • x) := by
  classical
  dsimp only
  ext z
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e,home,hit⟩ := (filled_incident_wall_label_iff disc K loops geometry embed L images label).mp ht
    apply (filled_incident_wall_label_iff disc K loops geometry embed L images label).mpr
    refine ⟨q • e,?_,?_⟩
    · rw [filled_germ_source_moves,home]
    · rw [filled_wall_of_germ_moves,equivariant,hit]
      rfl
  · intro h
    obtain ⟨e,home,rfl⟩ := (filled_incident_wall_label_iff disc K loops geometry embed L images label).mp h
    let t := label (Wall (q⁻¹ • e))
    have ht : t∈filledIncidentWallLabels disc K loops geometry embed L images label x := by
      apply (filled_incident_wall_label_iff disc K loops geometry embed L images label).mpr
      refine ⟨q⁻¹ • e,?_,rfl⟩
      rw [filled_germ_source_moves,home,inv_smul_smul]
    refine Finset.mem_image.mpr ⟨t,ht,?_⟩
    change q • label (Wall (q⁻¹ • e))=label (Wall e)
    rw [filled_wall_of_germ_moves,equivariant,smul_inv_smul]

theorem filled_chamber_weights_from_color_law
    {I : Type} [Fintype I] [Countable Z] (anchor : I→V) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (proper : ∀ᵐ c ∂μ.toMeasure,∀ x y,y∈N x → c x≠c y) :
    let facets (i : I) := filledIncidentWallLabels disc K loops geometry embed L images label (anchor i)
    let obs (i : I) := chamberType N k (facets i)
    ∃ d : ℕ,0<d ∧ ∃ weight : ∀ i,ChamberType N k (facets i)→ℕ,
      (∀ i,∑ a,weight i a=d) ∧
      (∀ i a,0<weight i a → ∃ c : Z→Fin (k+1),(∀ x y,y∈N x → c x≠c y) ∧ obs i c=a) ∧
      ∀ i j (S : Finset (ChamberType N k (facets i))) (T : Finset (ChamberType N k (facets j))),
        μ.toMeasure ((obs i) ⁻¹' (S:Set _))=μ.toMeasure ((obs j) ⁻¹' (T:Set _)) →
        (∑ a∈S,weight i a)=(∑ b∈T,weight j b) := by
  classical
  intro facets obs
  obtain ⟨d,positive,weight,total,nonzero,balances⟩ :=
    WellNestedWordProblem.CubicalGeometry.Gluing.finite_label_weights μ.toMeasure (fun i=>ChamberType N k (facets i)) obs
      (fun i a=>(CubicalGeometry.WallColoring.isClopen_chamberType_fiber N k (facets i) a).2.measurableSet)
  refine ⟨d,positive,weight,total,?_,balances⟩
  intro i a live
  by_contra absent
  exact ((nonzero i a).mp live) (measure_mono_null
    (fun c read good=>absent ⟨c,good,read⟩) (ae_iff.mp proper))

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_chamber_weights_from_color_law
