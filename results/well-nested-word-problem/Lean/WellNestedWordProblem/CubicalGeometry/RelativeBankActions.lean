import WellNestedWordProblem.CubicalGeometry.FilledUnorientedWalls
import WellNestedWordProblem.CubicalGeometry.FilledMetricAction
import WellNestedWordProblem.CubicalGeometry.FilledSquareMetrics
import WellNestedWordProblem.CubicalGeometry.RelativeWallCounts

/-! The oriented stabilizer acts on the bank and its relative
walls. Finiteness of the germ fibres and cocompactness on sites
give a finite set of representatives of bank directions. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3000000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "D" => (filledMetric disc K loops)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Orient" => (orientedWallOfFilledGerm disc K loops)
local notation "Rel" => (RelativeFilledWalls disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRelativeBankActions : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeRelativeBankActions : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeRelativeBankActions : MulAction Quo O := filledOrientedWallAction disc K loops

abbrev filledBankGroup (f : E) := MulAction.stabilizer Quo (Orient f)

local notation "J" => (filledBankGroup disc K loops)

theorem filled_bank_group_preserves_bank (f : E) (g : J f) : g.val • Bank f=Bank f := by
  have fix : g.val • Orient f=Orient f := g.property
  rw [←filled_oriented_bank_of_germ,←filled_wall_bank_moves,fix]

theorem filled_bank_group_moves_site {f : E} (g : J f) {x : V} (hx : x∈Bank f) :
    g.val • x∈Bank f := by
  have move : g.val • x∈g.val • Bank f := Set.smul_mem_smul_set hx
  rwa [filled_bank_group_preserves_bank disc K loops f g] at move

@[instance_reducible] def filledBankVertexAction (f : E) :
    @MulAction (J f) (Bank f) (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid := by
  let _ : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
  exact
    { smul := fun g x=>⟨g.val • x.val,filled_bank_group_moves_site disc K loops g x.property⟩
      one_smul := fun x=>Subtype.ext (one_smul Quo x.val)
      mul_smul := fun g h x=>Subtype.ext (mul_smul g.val h.val x.val) }

@[instance_reducible] def relativeFilledWallAction (f : E) :
    @MulAction (J f) (Rel (Bank f)) (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid := by
  let _ : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
  exact
    { smul := fun g w=>⟨g.val • w.val,by
        obtain ⟨e,read,atX,atY⟩ := w.property
        exact ⟨g.val • e,by rw [oriented_wall_of_filled_germ_moves,read],
          by rw [filled_germ_source_moves]; exact filled_bank_group_moves_site disc K loops g atX,
          by rw [filled_germ_target_moves]; exact filled_bank_group_moves_site disc K loops g atY⟩⟩
      one_smul := fun w=>Subtype.ext (one_smul Quo w.val)
      mul_smul := fun g h w=>Subtype.ext (mul_smul g.val h.val w.val) }

theorem filled_bank_group_cocompact (L : LocalFamily seeds) (f : E) : HasOrbitBank (J f) (Bank f) := by
  rw [←filled_oriented_bank_of_germ disc K loops f]
  exact filled_oriented_wall_bank_cocompact disc K loops L (Orient f)

variable (L : LocalFamily seeds)
variable (images : ∀ c : Finset (Orientation seeds),Good c→Finite ((stabilizer c).map (QuotientGroup.mk' K)))
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed L images loops in
theorem filled_germ_source_fiber_finite (x : V) : {e : E | Src e=x}.Finite := by
  refine (filled_metric_ball_finite disc K loops L images x 1).of_injOn (f:=Dst) ?_ ?_
  · intro a ha
    change (filledOrbitGraph disc K loops).dist x (Dst a)≤1
    rw [←show Src a=x from ha,
      SimpleGraph.dist_eq_one_iff_adj.mpr (filled_germ_is_adjacent disc K a)]
  · intro a ha b hb eq
    exact filled_germs_same_endpoints disc K geometry embed loops ((show Src a=x from ha).trans hb.symm) eq

include geometry embed L images in
theorem filled_bank_relative_germ_representatives (f : E) :
    ∃ R : Finset E,(∀ e∈R,Src e∈Bank f ∧ Dst e∈Bank f) ∧
      ∀ e : E,Src e∈Bank f→Dst e∈Bank f→∃ g : J f,∃ r∈R,e=g.val • r := by
  classical
  obtain ⟨I,finite,u,all⟩ := filled_bank_group_cocompact disc K loops L f
  let _ : Finite I := finite
  let F : Set E := (⋃ i : I,{e | Src e=u i}) ∩ {e | Src e∈Bank f ∧ Dst e∈Bank f}
  have fin : F.Finite := (Set.finite_iUnion (fun i=>filled_germ_source_fiber_finite disc K loops L images geometry embed (u i))).subset
    Set.inter_subset_left
  refine ⟨fin.toFinset,fun e h=>(fin.mem_toFinset.mp h).2,?_⟩
  intro e fromBank toBank
  have sourceIn := fromBank
  rw [←all] at sourceIn
  obtain ⟨i,g,read⟩ := sourceIn
  let r : E := g.val⁻¹ • e
  have src : Src r=u i := by
    change Src (g.val⁻¹ • e)=u i
    rw [filled_germ_source_moves,←read,inv_smul_smul]
  have srcBank : Src r∈Bank f := by
    change Src (g.val⁻¹ • e)∈Bank f
    rw [filled_germ_source_moves]
    exact filled_bank_group_moves_site disc K loops g⁻¹ fromBank
  have dstBank : Dst r∈Bank f := by
    change Dst (g.val⁻¹ • e)∈Bank f
    rw [filled_germ_target_moves]
    exact filled_bank_group_moves_site disc K loops g⁻¹ toBank
  exact ⟨g,r,fin.mem_toFinset.mpr ⟨Set.mem_iUnion.mpr ⟨i,src⟩,srcBank,dstBank⟩,(smul_inv_smul g.val e).symm⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_relative_germ_representatives
