import WellNestedWordProblem.CubicalGeometry.FilledWallCuts

/-! In the actual filled graph, a halfspace is convex.
Once a geodesic crosses its wall, the crossing edge itself
can be used as the representative of the same distance cut. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)

theorem filled_directed_side_convex_from_source (e : FilledOrbitGerm disc K)
    {z y : V} (endInside : y∈Side e)
    (on : (H).dist (Src e) z+(H).dist z y=(H).dist (Src e) y) : z∈Side e := by
  by_contra! outside
  have compared := (filled_directed_side_distance disc K loops).mp endInside
  have other := (filled_other_side_distance disc K loops).mp outside
  have middle := ((filled_orbit_graph_connected disc K loops) (Dst e) z).dist_triangle_left y
  omega

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_first_step_towards {x z : V} (different : x≠z) :
    ∃ u,(H).Adj x u ∧ (H).dist u z+1=(H).dist x z := by
  have pos : filledDepth disc K geometry embed loops z x≠0 := by
    intro zero
    exact different (filled_depth_zero disc K geometry embed loops z zero)
  obtain ⟨u,e,depth⟩ := filled_depth_descends disc K geometry embed loops z x pos
  refine ⟨u,e.symm,?_⟩
  simpa only [filled_depth_eq_distance,SimpleGraph.dist_comm] using depth

theorem filled_tail_of_shortest_route {u x y z : V}
    (edge : (H).Adj x u) (toZ : (H).dist u z+1=(H).dist x z)
    (toY : (H).dist x z+(H).dist z y=(H).dist x y) :
    (H).dist u z+(H).dist z y=(H).dist u y ∧ (H).dist u y+1=(H).dist x y := by
  have upper := ((filled_orbit_graph_connected disc K loops) u z).dist_triangle_left y
  have bound := edge.reachable.dist_triangle_left y
  have near := SimpleGraph.dist_eq_one_iff_adj.mpr edge
  omega

include geometry embed in
theorem filled_directed_side_convex (f : FilledOrbitGerm disc K)
    {x z y : V} (start : x∈Side f) (finish : y∈Side f)
    (within : (H).dist x z+(H).dist z y=(H).dist x y) : z∈Side f := by
  have byDist (n : ℕ) (x : V) (distZ : (H).dist x z=n)
      (start : x∈Side f) (within : (H).dist x z+(H).dist z y=(H).dist x y) : z∈Side f := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases equal : x=z
      · exact equal ▸ start
      · obtain ⟨u,near,le⟩ := filled_first_step_towards disc K loops geometry embed equal
        have tail := (filled_tail_of_shortest_route disc K loops near le within).1
        by_cases inSide : u∈Side f
        · exact ih ((H).dist u z) (by omega) u rfl inSide tail
        · obtain ⟨e,src,tip⟩ := filled_adjacency_has_germ disc K near
          have aligns := filled_crossing_germ_reads_same_side disc K loops geometry embed f e
            (src.symm ▸ start) (tip.symm ▸ inSide)
          rw [←aligns]
          exact filled_directed_side_convex_from_source disc K loops e
            (aligns.symm ▸ finish) (src.symm ▸ within)
  exact byDist ((H).dist x z) x rfl start within

include geometry embed in
theorem filled_opposite_directed_side_convex (f : FilledOrbitGerm disc K)
    {x z y : V} (start : x∉Side f) (finish : y∉Side f)
    (within : (H).dist x z+(H).dist z y=(H).dist x y) : z∉Side f := by
  change z∈(Side f)ᶜ
  rw [←filled_reverse_directed_side]
  apply filled_directed_side_convex disc K loops geometry embed (reverseFilledGerm disc K f) _ _ within
  · rwa [filled_reverse_directed_side]
  · rwa [filled_reverse_directed_side]

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_directed_side_convex
