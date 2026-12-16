import WellNestedWordProblem.CubicalGeometry.OrbitVotes
import WellNestedWordProblem.CubicalGeometry.FillingOrbitSquares

/-! Proper wall distance on principal orientations gives finite
stabilizers throughout the principal cubical component. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] (seeds : List (Set G))

def principalWallDistance (x y : G) : ℕ :=
  ((principal seeds x).chosen \ (principal seeds y).chosen).ncard

theorem proper_principal_wall_distance_gives_finite_vertex_stabilizers
    (disc : Discrete seeds)
    (proper : ∀ R : ℕ, {g : G | principalWallDistance seeds 1 g≤R}.Finite) :
    letI := vertexAction disc
    ∀ v : Vertices seeds, Finite (MulAction.stabilizer G v) := by
  let _ := vertexAction disc
  intro v
  have connected : (dualGraph seeds).Reachable (principal seeds 1) v.val := v.property
  obtain ⟨p⟩ := connected
  let R := p.length+p.length
  have bounded (g : G) (fixed : g • v=v) : principalWallDistance seeds 1 g≤R := by
    have eq : translateChoice g v.val=v.val := congrArg Subtype.val fixed
    let translate := p.map (graphTranslate g)
    have starts : translateChoice g (principal seeds 1)=principal seeds g := by rw [translate_principal,mul_one]
    have after : ∃ q : (dualGraph seeds).Walk (principal seeds g) v.val, q.length=p.length := by
      have q : ∃ w : (dualGraph seeds).Walk (translateChoice g (principal seeds 1)) (translateChoice g v.val),
          w.length=p.length := ⟨translate,Walk.length_map (graphTranslate g) p⟩
      rwa [starts,eq] at q
    obtain ⟨q,len⟩ := after
    have near := (dualGraph seeds).dist_le (p.append q.reverse)
    rw [Walk.length_append,Walk.length_reverse,len] at near
    have finite : ((principal seeds (1:G)).chosen \ (principal seeds g).chosen).Finite :=
      (disc 1 g).subset (by
        rintro U ⟨⟨wall,yes⟩,no⟩
        exact ⟨wall,fun same => no ⟨wall,same.mp yes⟩⟩)
    change ((principal seeds (1:G)).chosen \ (principal seeds g).chosen).ncard≤R
    rwa [←distance_eq_walls _ _ finite]
  exact ((proper R).subset (fun g h => bounded g h)).to_subtype

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.proper_principal_wall_distance_gives_finite_vertex_stabilizers
