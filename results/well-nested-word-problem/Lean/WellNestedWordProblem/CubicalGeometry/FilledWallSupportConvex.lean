import WellNestedWordProblem.CubicalGeometry.FilledUnorientedWalls
import WellNestedWordProblem.CubicalGeometry.FilledMetricAction
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber
import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds

/-! The union of the two banks is convex. A geodesic to the
other side contains a bank point at the first crossing.
The wall stabilizer is cocompact on this union. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients
attribute [local instance] Electric.Combing.toGroup
noncomputable section
open scoped Pointwise Classical

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "D" => (filledMetric disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_bank_between_opposite_sides (f : FilledOrbitGerm disc K) {x y : V}
    (start : x∈Side f) (finish : y∉Side f) : ∃ u∈Bank f,(D).d x u+(D).d u y=(D).d x y := by
  obtain ⟨p,first,last,len⟩ := filled_metric_geodesic disc K loops x y
  have initial : p.v 0∈Side f := by
    change p.first∈Side f
    rwa [first]
  have final : p.v p.n∉Side f := by
    change p.last∉Side f
    rwa [last]
  have found (k : ℕ) (out : p.v k∉Side f) :
      ∃ i,i<k ∧ p.v i∈Side f ∧ p.v (i+1)∉Side f := by
    induction k with
    | zero => exact (out initial).elim
    | succ k ih =>
      by_cases before : p.v k∈Side f
      · exact ⟨k,Nat.lt_succ_self _,before,out⟩
      · obtain ⟨i,below,yes,no⟩ := ih before
        exact ⟨i,by omega,yes,no⟩
  obtain ⟨j,jp,inside,out⟩ := found p.n final
  have length : (D).d (p.v j) (p.v (j+1))=1 := by
    rw [p.iso j (j+1) (by omega) (by omega)]
    omega
  have adjacent : (H).Adj (p.v j) (p.v (j+1)) := SimpleGraph.dist_eq_one_iff_adj.mp length
  have inBank := (filled_wall_bank_iff_has_crossing disc K loops geometry embed f (p.v j)).mpr
    ⟨inside,p.v (j+1),adjacent,out⟩
  refine ⟨p.v j,inBank,?_⟩
  rw [←first,←last,p.from_first j jp.le,p.to_last j jp.le,p.endpoints]
  omega

include geometry embed in
private theorem filled_bank_contains_middle_on_its_side (f : FilledOrbitGerm disc K) {x z y : V}
    (xBank : x∈Bank f) (zInside : z∈Side f) (yOutside : y∉Side f)
    (middle : (D).d x z+(D).d z y=(D).d x y) : z∈Bank f := by
  obtain ⟨u,bank,along⟩ := filled_bank_between_opposite_sides disc K loops geometry embed f zInside yOutside
  have first := (D).triangle x z u
  have last := (D).triangle x u y
  have atZ : (D).d x z+(D).d z u=(D).d x u := by omega
  exact filled_wall_bank_convex disc K loops geometry embed f xBank bank atZ

include geometry embed in
theorem filled_two_banks_convex (f : FilledOrbitGerm disc K) : GateBridge.Convex (D) (Bank f∪Bank (Rev f)) := by
  intro x hx y hy z within
  rcases hx with leftX|rightX <;> rcases hy with leftY|rightY
  · exact .inl (filled_wall_bank_convex disc K loops geometry embed f leftX leftY within)
  · have xIn : x∈Side f := filled_wall_bank_in_side disc K loops f leftX
    have yOut : y∉Side f := by
      have h := filled_wall_bank_in_side disc K loops (Rev f) rightY
      rwa [filled_reverse_directed_side] at h
    by_cases zIn : z∈Side f
    · exact .inl (filled_bank_contains_middle_on_its_side disc K loops geometry embed f leftX zIn yOut within)
    · have z' : z∈Side (Rev f) := by rwa [filled_reverse_directed_side]
      have x' : x∉Side (Rev f) := by rwa [filled_reverse_directed_side,Set.mem_compl_iff,not_not]
      have rev : (D).d y z+(D).d z x=(D).d y x := by
        rw [(D).symm y z,(D).symm z x,(D).symm y x,Nat.add_comm,within]
      exact .inr (filled_bank_contains_middle_on_its_side disc K loops geometry embed (Rev f) rightY z' x' rev)
  · have yIn : y∈Side f := filled_wall_bank_in_side disc K loops f leftY
    have xOut : x∉Side f := by
      have h := filled_wall_bank_in_side disc K loops (Rev f) rightX
      rwa [filled_reverse_directed_side] at h
    by_cases zIn : z∈Side f
    · have rev : (D).d y z+(D).d z x=(D).d y x := by
        rw [(D).symm y z,(D).symm z x,(D).symm y x,Nat.add_comm,within]
      exact .inl (filled_bank_contains_middle_on_its_side disc K loops geometry embed f leftY zIn xOut rev)
    · have z' : z∈Side (Rev f) := by rwa [filled_reverse_directed_side]
      have y' : y∉Side (Rev f) := by rwa [filled_reverse_directed_side,Set.mem_compl_iff,not_not]
      exact .inr (filled_bank_contains_middle_on_its_side disc K loops geometry embed (Rev f) rightX z' y' within)
  · exact .inr (filled_wall_bank_convex disc K loops geometry embed (Rev f) rightX rightY within)

variable [K.Normal]
local notation "W" => (FilledWall disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledWallSupportConvex : MulAction (G⧸K) V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledWallSupportConvex : MulAction (G⧸K) (FilledOrbitGerm disc K) := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledWallSupportConvex : MulAction (G⧸K) W := filledWallAction disc K loops

omit [K.Normal] in
include geometry embed in
theorem filled_wall_support_convex (u : W) : GateBridge.Convex (D) (filledWallSupport disc K loops u) := by
  obtain ⟨w,rfl⟩ := Quotient.mk_surjective u
  obtain ⟨f,eq⟩ := w.property
  have read : orientedWallOfFilledGerm disc K loops f=w := Subtype.ext eq
  change GateBridge.Convex (D)
    (filledOrientedWallBank disc K loops w∪filledOrientedWallBank disc K loops (filledWallComplement disc K loops w))
  rw [←read,filled_wall_complement_of_germ,filled_oriented_bank_of_germ,filled_oriented_bank_of_germ]
  exact filled_two_banks_convex disc K loops geometry embed f

theorem filled_wall_support_cocompact (L : LocalFamily seeds) (u : W) :
    HasOrbitBank (MulAction.stabilizer (G⧸K) u) (filledWallSupport disc K loops u) := by
  have fibre := MalnormalSpecialQuotients.equivariant_fiber_orbit_bank (filled_germs_have_finite_orbit_bank disc K L)
    (filledWallOfGerm disc K loops) (filled_wall_of_germ_moves disc K loops) u
  have bank := equivariant_image_orbit_bank fibre (Src) (filled_germ_source_moves disc K)
  have same : (Src) '' {e | filledWallOfGerm disc K loops e=u}=filledWallSupport disc K loops u :=
    Set.ext (fun x=>⟨fun ⟨e,hit,eq⟩=>(filled_wall_support_has_crossing_germ disc K loops u x).mpr ⟨e,eq,hit⟩,
      fun atX=>by obtain ⟨e,eq,hit⟩ := (filled_wall_support_has_crossing_germ disc K loops u x).mp atX
                  exact ⟨e,hit,eq⟩⟩)
  rwa [same] at bank

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_support_convex
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_support_cocompact
