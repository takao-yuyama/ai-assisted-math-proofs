import WellNestedWordProblem.CubicalGeometry.FilledWallSupportConvex
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer

/-! The stabilizers of the actual unoriented walls are
quasiconvex in the filled group. They act cocompactly on
their convex supporting vertices. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
open scoped Pointwise Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "D" => (filledMetric disc K loops)
local notation "Support" => (filledWallSupport disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledWallStabilizers : MulAction (G⧸K) V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledWallStabilizers : MulAction (G⧸K) W := filledWallAction disc K loops

omit [K.Normal] in
theorem filled_wall_support_nonempty (w : W) : (Support w).Nonempty := by
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective w
  obtain ⟨f,read⟩ := u.property
  have eq : orientedWallOfFilledGerm disc K loops f=u := Subtype.ext read
  refine ⟨filledGermSource disc K f,(filled_wall_support_has_crossing_germ disc K loops _ _).mpr ?_⟩
  exact ⟨f,rfl,congrArg (unorientedFilledWall disc K loops) eq⟩

theorem filled_wall_stabilizers_quasiconvex
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (d : Distance (G⧸K)) (C : ℕ) (hyperbolic : WellNestedWordProblem.Geometry.Rips.FourPoint d C) (geodesic : Geodesic d)
    (left : ∀ g x y : G⧸K,d.d (g*x) (g*y)=d.d x y)
    (finite : {g : G⧸K | d.d 1 g ≤ 1}.Finite) (w : W) :
    ∃ Q : ℕ, ∀ p : Arc d,p.first∈MulAction.stabilizer (G⧸K) w →
      p.last∈MulAction.stabilizer (G⧸K) w → ∀ j ≤ p.n,
      ∃ g∈MulAction.stabilizer (G⧸K) w,d.d (p.v j) g ≤ Q := by
  obtain ⟨o,member⟩ := filled_wall_support_nonempty disc K loops w
  let S := MulAction.stabilizer (G⧸K) w
  have stays (g : G⧸K) (inside : g∈S) : g • Support w=Support w := by
    rw [←filled_wall_support_moves,show g • w=w from inside]
  obtain ⟨M,lip⟩ := orbit_lipschitz_of_finite_unit_ball o geodesic
    (filled_metric_action_isometric disc K loops) left finite
  exact convex_cocompact_carrier_group_quasiconvex C hyperbolic (filled_metric_geodesic disc K loops) _
    (filled_wall_support_convex disc K loops geometry embed w) o member S stays
    (filled_wall_support_cocompact disc K loops L w) (filled_metric_action_isometric disc K loops) left
    (filled_metric_action_proper disc K loops L images o) M lip

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_stabilizers_quasiconvex
