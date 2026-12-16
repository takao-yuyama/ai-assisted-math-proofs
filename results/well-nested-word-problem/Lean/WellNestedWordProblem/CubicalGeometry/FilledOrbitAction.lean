import WellNestedWordProblem.CubicalGeometry.FilledOrbitBipartite
import WellNestedWordProblem.MalnormalSpecialQuotients.NormalOrbitAction

/-! The quotient group acts by isometries on the actual filled
orbit graph. The action on projected edges comes from ambient
translation before the filling. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical SimpleGraph
attribute [local instance] Electric.Combing.toGroup

noncomputable section
variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds)
variable (K : Subgroup G) [K.Normal]

@[instance_reducible] def filledOrbitGroupAction : MulAction (G⧸K) (FilledOrbitVertex disc K) :=
  letI := vertexAction disc
  normalOrbitQuotientAction K

local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledOrbitAction : MulAction (G⧸K) (FilledOrbitVertex disc K) := filledOrbitGroupAction disc K

theorem filled_orbit_group_moves_projected_vertex (g : G) (v : Vertices seeds) :
    letI := vertexAction disc
    (QuotientGroup.mk g : G⧸K) • filledVertex disc K v=filledVertex disc K (g • v) := by
  let _ := vertexAction disc
  exact normal_orbit_quotient_action_at_point K g v

theorem filled_orbit_group_moves_adjacency (a : G⧸K) {x y : FilledOrbitVertex disc K}
    (adj : FilledOrbitAdj disc K x y) : FilledOrbitAdj disc K (a • x) (a • y) := by
  let _ := vertexAction disc
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨u,v,step,rfl,rfl⟩ := adj
  exact ⟨g • u,g • v,translate_edge g step,(filled_orbit_group_moves_projected_vertex disc K g u).symm,
    (filled_orbit_group_moves_projected_vertex disc K g v).symm⟩

def filledOrbitGraphAutomorphism (loops : CubicalOrbitLoops seeds disc K) (a : G⧸K) :
    (filledOrbitGraph disc K loops) ≃g (filledOrbitGraph disc K loops) where
  toEquiv := MulAction.toPerm a
  map_rel_iff' := by
    intro x y
    change FilledOrbitAdj disc K (a • x) (a • y) ↔ FilledOrbitAdj disc K x y
    constructor
    · intro adj
      have back := filled_orbit_group_moves_adjacency disc K a⁻¹ adj
      simpa only [inv_smul_smul] using back
    · exact filled_orbit_group_moves_adjacency disc K a

theorem filled_orbit_action_isometric (loops : CubicalOrbitLoops seeds disc K) (a : G⧸K)
    (x y : FilledOrbitVertex disc K) :
    (filledOrbitGraph disc K loops).dist (a • x) (a • y)=
      (filledOrbitGraph disc K loops).dist x y := by
  let H := filledOrbitGraph disc K loops
  let f := filledOrbitGraphAutomorphism disc K loops a
  have connected := filled_orbit_graph_connected disc K loops
  obtain ⟨p,pLen⟩ := (connected x y).exists_walk_length_eq_dist
  obtain ⟨q,qLen⟩ := (connected (a • x) (a • y)).exists_walk_length_eq_dist
  apply Nat.le_antisymm
  · have upper := SimpleGraph.dist_le (p.map f.toHom)
    change H.dist (a • x) (a • y)≤_ at upper
    simpa only [SimpleGraph.Walk.length_map,pLen] using upper
  · have upper := SimpleGraph.dist_le (q.map f.symm.toHom)
    change H.dist (a⁻¹ • (a • x)) (a⁻¹ • (a • y))≤_ at upper
    simpa only [inv_smul_smul,SimpleGraph.Walk.length_map,qLen] using upper

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_orbit_action_isometric
