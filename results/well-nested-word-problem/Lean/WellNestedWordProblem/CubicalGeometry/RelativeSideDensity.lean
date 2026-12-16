import WellNestedWordProblem.CubicalGeometry.RelativeBankActions
import WellNestedWordProblem.CubicalGeometry.RelativeFilledBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.AllBasedWallProjections

/-! An orbit point can be chosen on the required side of any
relative wall at uniformly bounded additional cost. Only the
finitely many orbits of relative germs need witness points. -/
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
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "J" => (filledBankGroup disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRelativeSideDensity : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeRelativeSideDensity : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeRelativeSideDensity : MulAction Quo (FilledOrientedWall disc K loops) := filledOrientedWallAction disc K loops

variable (L : LocalFamily seeds)
variable (images : ∀ c : Finset (Orientation seeds),Good c→Finite ((stabilizer c).map (QuotientGroup.mk' K)))
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed L images in
theorem filled_bank_orbit_dense_on_each_nonempty_side (f : E) (o : Bank f) :
    ∃ B : ℕ,∀ q : E,(∃ g : J f,g.val • o.val∈Side q) →
      ∀ x∈Bank f, x∈Side q→∃ g : J f,g.val • o.val∈Side q ∧ (D).d x (g.val • o.val)≤B := by
  classical
  have convex : Convex D (Bank f) := fun _ hx _ hy _ h=>filled_wall_bank_convex disc K loops geometry embed f hx hy h
  obtain ⟨M,near⟩ := finite_orbit_bank_has_uniform_distance_to_orbit
    (filled_metric_action_isometric disc K loops) (J f) (Bank f) o.val
    (filled_bank_group_cocompact disc K loops L f)
  obtain ⟨R,_,covers⟩ := filled_bank_relative_germ_representatives disc K loops L images geometry embed f
  let cost (r : E) := if existsSide : ∃ g : J f,g.val • o.val∈Side r then
      (D).d (Src r) ((Classical.choose existsSide).val • o.val) else 0
  let C := R.sup cost
  refine ⟨M+C,fun q live x atX yes=>?_⟩
  obtain ⟨h,hMember,close⟩ := near x atX
  let h' : J f := ⟨h,hMember⟩
  by_cases hSide : h • o.val∈Side q
  · exact ⟨h',hSide,close.trans (Nat.le_add_right ..)⟩
  · have atH : h • o.val∈Bank f := filled_bank_group_moves_site disc K loops h' o.property
    obtain ⟨z,inBank,between⟩ := filled_bank_between_opposite_sides disc K loops geometry embed q yes hSide
    obtain ⟨_,a,start,side,finish⟩ := filled_bank_site_between_stays_relative disc K loops convex atX atH inBank hSide between
    obtain ⟨g,r,atR,reads⟩ := covers a (start.symm ▸ convex x atX (h • o.val) atH z between) finish
    have movedSide : Side q=g.val • Side r := by
      rw [←side,reads,filled_directed_side_moves]
    have movedStart : z=g.val • Src r := by rw [←start,reads,filled_germ_source_moves]
    have existsSide : ∃ k : J f,k.val • o.val∈Side r := by
      obtain ⟨b,good⟩ := live
      rw [movedSide] at good
      have eq : b.val • o.val=g.val • ((g⁻¹*b).val • o.val) := by
        change b.val • o.val=g.val • ((g.val⁻¹*b.val) • o.val)
        rw [mul_smul,smul_inv_smul]
      rw [eq] at good
      exact ⟨g⁻¹*b,Set.smul_mem_smul_set_iff.mp good⟩
    let k := Classical.choose existsSide
    have small : (D).d (Src r) (k.val • o.val)≤C := by
      have hle : cost r≤C := Finset.le_sup atR
      rwa [show cost r=(D).d (Src r) (k.val • o.val) from dif_pos existsSide] at hle
    have inside : (g*k).val • o.val∈Side q := by
      change (g.val*k.val) • o.val∈Side q
      rw [movedSide,mul_smul]
      exact Set.smul_mem_smul_set (Classical.choose_spec existsSide)
    have nearZ : (D).d z ((g*k).val • o.val)≤C := by
      change (D).d z ((g.val*k.val) • o.val)≤C
      rwa [movedStart,mul_smul,filled_metric_action_isometric disc K loops]
    refine ⟨g*k,inside,?_⟩
    have triangle := (D).triangle x z ((g*k).val • o.val)
    omega

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_orbit_dense_on_each_nonempty_side
