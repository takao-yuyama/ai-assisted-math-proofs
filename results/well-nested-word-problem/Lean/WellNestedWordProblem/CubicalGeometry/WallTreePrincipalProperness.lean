import WellNestedWordProblem.CubicalGeometry.TreeWallsFiniteStabilizers
import WellNestedWordProblem.CubicalGeometry.TransverseTreeWalls
import WellNestedWordProblem.CubicalGeometry.ProperCocompactWallData

/-! The principal dual of a tree of wallspaces has finite vertex
stabilizers when the piece stabilizers act properly on their wall
families and the transverse walls of the tree are present. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G]

theorem stabilizer_has_bounded_principal_distance {seeds : List (Set G)} (disc : Discrete seeds)
    (v : Orientation seeds) (reach : (dualGraph seeds).Reachable (principal seeds 1) v) :
    ∃ R : ℕ,∀ g∈orientationStabilizer v,principalWallDistance seeds 1 g≤R := by
  classical
  obtain ⟨R,diffBound⟩ := stabilizer_bound v ⟨(walk_bound reach.some).1,(walk_bound reach.symm.some).1⟩
  refine ⟨R,fun g hg => ?_⟩
  let U := (principal seeds (1 : G)).chosen\(principal seeds g).chosen
  have finite : U.Finite := (walk_bound (principal_reachable disc 1 g).some).1
  change U.ncard≤R
  rw [Set.ncard_eq_toFinset_card _ finite]
  apply diffBound 1 (orientationStabilizer v).one_mem g hg
  intro S h
  have m : S∈U := finite.mem_toFinset.mp h
  exact ⟨m.1.1,m.1.2,fun gmem => m.2 ⟨m.1.1,gmem⟩⟩

variable {W V T : Type} [MulAction G W] [MulAction G V] [MulAction G T] {X : SimpleGraph T}

theorem finite_orientation_stabilizers_of_tree_wallspaces
    (tree : X.IsTree) (side : W→V→Bool) (o : V) (reps : List W)
    (cover : ∀ w : W,∃ w₀∈reps,∃ g : G,w=g • w₀)
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (project : V→T) (onto : Function.Surjective project)
    (equivariant : ∀ (g : G) x,project (g • x)=g • project x)
    (isometry : ∀ (g : G) x y,X.dist (g • x) (g • y)=X.dist x y)
    (types : ∀ (g : G) x,¬X.Adj x (g • x))
    (embed : X.Dart ↪ W)
    (read : ∀ d x,side (embed d) x=transverseSign d (project x))
    (locallyProper : ∀ x (r : ℕ),
      {g : G | g • project x=project x ∧ (physicalSeparators side x (g • x)).ncard≤r}.Finite) :
    let seeds := reps.map (pulledSide (G:=G) side o)
    ∀ v : Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) v →
      Finite (orientationStabilizer v) := by
  dsimp only
  intro v reach
  let seeds := reps.map (pulledSide (G:=G) side o)
  have disc : Discrete seeds := equivariant_wall_orbits_yield_discrete_seeds side o reps natural finite
  obtain ⟨R,near⟩ := stabilizer_has_bounded_principal_distance disc v reach
  obtain ⟨M,multiple⟩ := physical_wall_count_le_principal_wall_count side o reps cover natural finite
  apply bounded_subgroup_of_wall_tree_is_finite side o tree project onto equivariant isometry types
    (transverse_walls_dominate_tree_distance tree side project embed read finite) locallyProper natural finite
    (orientationStabilizer v) (M*(2*R))
  intro h
  have compare := (multiple 1 h.val).trans
    (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 (near h.val h.property)))
  rwa [one_smul] at compare

theorem proper_cocompact_wall_family_of_tree_wallspaces
    (tree : X.IsTree) (side : W→V→Bool) (o : V) (reps : List W)
    (cover : ∀ w : W,∃ w₀∈reps,∃ g : G,w=g • w₀)
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (project : V→T) (onto : Function.Surjective project)
    (equivariant : ∀ (g : G) x,project (g • x)=g • project x)
    (isometry : ∀ (g : G) x y,X.dist (g • x) (g • y)=X.dist x y)
    (types : ∀ (g : G) x,¬X.Adj x (g • x))
    (embed : X.Dart ↪ W)
    (read : ∀ d x,side (embed d) x=transverseSign d (project x))
    (locallyProper : ∀ x (r : ℕ),
      {g : G | g • project x=project x ∧ (physicalSeparators side x (g • x)).ncard≤r}.Finite)
    {B : Type} {eval : B→G} (m : Marking eval) (δ Q : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (halfspaces : ∀ U∈orbits (reps.map (pulledSide (G:=G) side o)), SetConvex (wordDistance m) U Q) :
    let seeds := reps.map (pulledSide (G:=G) side o)
    Nonempty (LocalFamily seeds) ∧ ∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c) := by
  dsimp only
  exact cocompact_wall_family_of_finite_orientation_stabilizers _ m δ Q hyp
    (equivariant_wall_orbits_yield_discrete_seeds side o reps natural finite)
    (finite_orientation_stabilizers_of_tree_wallspaces tree side o reps cover natural finite project onto
      equivariant isometry types embed read locallyProper) halfspaces

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_orientation_stabilizers_of_tree_wallspaces

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.proper_cocompact_wall_family_of_tree_wallspaces
