import WellNestedWordProblem.CubicalGeometry.WallSeparationProperAction
import WellNestedWordProblem.CubicalGeometry.StabilizerQuasiconvex

/-! Proper separation and uniform quasiconvexity of the two sides
supply a proper cocompact principal cubical action. In particular
the finite cell family used for torsion detection is available. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T : Type} [GroupLaw G] {ev : T→G} (seeds : List (Set G))

private theorem free_of_subsingleton_group (H : Type) [Group H] [Subsingleton H] :
    IsFreeGroup H := by
  apply IsFreeGroup.ofUniqueLift PEmpty PEmpty.elim
  intro K _ f
  refine ⟨1,fun x => PEmpty.elim x,?_⟩
  intro g _
  ext x
  have eq : x=1 := Subsingleton.elim ..
  rw [eq,map_one,map_one]

theorem proper_wall_distance_finite_orientation_stabilizer
    (disc : Discrete seeds)
    (proper : ∀ R : ℕ, {g : G | principalWallDistance seeds 1 g≤R}.Finite)
    (v : Orientation seeds) (reach : (dualGraph seeds).Reachable (principal seeds 1) v) :
    Finite (orientationStabilizer v) := by
  let _ := vertexAction disc
  let z : Vertices seeds := ⟨v,reach⟩
  have _ : Finite (MulAction.stabilizer G z) :=
    proper_principal_wall_distance_gives_finite_vertex_stabilizers seeds disc proper z
  let f (g : orientationStabilizer v) : MulAction.stabilizer G z :=
    ⟨g.val,Subtype.ext ((at_point g.val v).mp g.property)⟩
  exact Finite.of_injective f (fun a b e => Subtype.ext (congrArg (fun g : MulAction.stabilizer G z => g.val) e))

theorem finite_cell_stabilizers_of_finite_orientation_stabilizers
    (finite : ∀ v : Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) v →
      Finite (orientationStabilizer v))
    (c : Finset (Orientation seeds)) (good : Good c) : Finite (stabilizer c) := by
  obtain ⟨v,mem,_,_,_,_⟩ := good.1
  let H := (pointGroup c).subgroupOf (stabilizer c)
  let _ : H.FiniteIndex := point_index c
  let _ : Finite (orientationStabilizer v) := finite v (good.2 v mem)
  have le : pointGroup c≤orientationStabilizer v := Finset.inf_le mem
  let f (x : H) : orientationStabilizer v := ⟨x.val.val,le x.property⟩
  have subgroupFinite : Finite H :=
    Finite.of_injective f (fun a b e => Subtype.ext (Subtype.ext
      (congrArg (fun g : orientationStabilizer v => g.val) e)))
  exact (Subgroup.finite_iff_finite_and_finiteIndex H).mpr ⟨subgroupFinite,inferInstance⟩

theorem proper_wall_distance_finite_cell_stabilizers
    (disc : Discrete seeds)
    (proper : ∀ R : ℕ, {g : G | principalWallDistance seeds 1 g≤R}.Finite)
    (c : Finset (Orientation seeds)) (good : Good c) : Finite (stabilizer c) :=
  finite_cell_stabilizers_of_finite_orientation_stabilizers seeds
    (proper_wall_distance_finite_orientation_stabilizer seeds disc proper) c good

theorem cocompact_wall_family_of_finite_orientation_stabilizers
    (m : Marking ev) (C Q : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (disc : Discrete seeds)
    (finite : ∀ v : Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) v →
      Finite (orientationStabilizer v))
    (halfspaces : ∀ U∈orbits seeds, SetConvex (wordDistance m) U Q) :
    Nonempty (LocalFamily seeds) ∧ ∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c) := by
  obtain ⟨reps,covers⟩ := finite_cube_orbits m C hyp disc Q halfspaces
  refine ⟨local_family disc ⟨reps,fun c h => covers c h.1 h.2⟩ ?_,finite_cell_stabilizers_of_finite_orientation_stabilizers seeds finite⟩
  intro v reach
  let _ := finite v reach
  exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mpr ⟨⊥,inferInstance,free_of_subsingleton_group _⟩

theorem proper_cocompact_principal_wall_family
    (m : Marking ev) (C Q : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (disc : Discrete seeds)
    (proper : ∀ R : ℕ, {g : G | principalWallDistance seeds 1 g≤R}.Finite)
    (halfspaces : ∀ U∈orbits seeds, SetConvex (wordDistance m) U Q) :
    Nonempty (LocalFamily seeds) ∧ ∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c) :=
  cocompact_wall_family_of_finite_orientation_stabilizers seeds m C Q hyp disc
    (proper_wall_distance_finite_orientation_stabilizer seeds disc proper) halfspaces

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.proper_cocompact_principal_wall_family
