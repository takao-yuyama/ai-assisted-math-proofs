import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedChamberHalfspaces
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualWallStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity
import WellNestedWordProblem.CubicalGeometry.OrientedSquareWalls

/-! A nontrivial principal halfspace has a unique physical wall
in any isometric Artin chart of the principal dual. The chart
preserves the unoriented cut through all vertices. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V : Type} [GroupLaw G] {seeds : List (Set G)}
variable {E : L→L→Prop} {Y : Local E V} {o : V} [Fintype L] [Finite V]

variable (ir : ∀ a,¬E a a)
variable (φ : Vertices seeds≃sites Y o)
variable (isometric : ∀ x y,(metric Y o).d (φ x) (φ y)=
  (regionDistance (principal seeds 1)).d x y)

def dualCutMatchesPhysicalWall (φ : Vertices seeds→sites Y o) (U : Set G) (w : PhysicalWall E) : Prop :=
  ∀ x y : Vertices seeds,¬(U∈x.val.chosen ↔ U∈y.val.chosen) ↔
    developedArtinSign w (φ x)≠developedArtinSign w (φ y)

include ir isometric in
private theorem dual_cut_at_positive_artin_edge {x y : Vertices seeds}
    (e : (dualGraph seeds).Adj x.val y.val)
    (d : ArtinDevelopedEdge Y o) (p : d.2.initial=φ x) (q : d.2.terminal=φ y) :
    dualCutMatchesPhysicalWall φ (discardedHalfspace e) d.2.physicalWall := by
  have read (x' : Vertices seeds) : discardedHalfspace e∈x'.val.chosen ↔
      developedArtinSign d.2.physicalWall (φ x')=developedArtinSign d.2.physicalWall d.2.initial := by
    rw [developed_artin_wall_side_is_closer_side ir d,p,q,isometric,isometric]
    exact dual_halfspace_at_edge_is_closer_side e x'
  intro a b
  rw [read,read]
  generalize developedArtinSign d.2.physicalWall (φ a)=u
  generalize developedArtinSign d.2.physicalWall (φ b)=v
  generalize developedArtinSign d.2.physicalWall d.2.initial=w
  cases u <;> cases v <;> cases w <;> decide

include ir isometric in
theorem dual_edge_cut_matches_physical_wall {x y : Vertices seeds}
    (e : (dualGraph seeds).Adj x.val y.val) :
    ∃ w : PhysicalWall E,dualCutMatchesPhysicalWall φ (discardedHalfspace e) w := by
  have unit := SimpleGraph.dist_eq_one_iff_adj.mpr e
  obtain ⟨a,d,⟨p,q⟩|⟨p,q⟩⟩ := developed_metric_unit_is_native_edge ((isometric x y).trans unit)
  · exact ⟨d.physicalWall,dual_cut_at_positive_artin_edge ir φ isometric e ⟨a,d⟩ p q⟩
  · have h := dual_cut_at_positive_artin_edge ir φ isometric e.symm ⟨a,d⟩ p q
    have opposite : discardedHalfspace e.symm=(discardedHalfspace e)ᶜ :=
      discarded_of_reverse e
    rw [opposite] at h
    refine ⟨d.physicalWall,?_⟩
    intro a b
    have a' : (discardedHalfspace e)ᶜ∈a.val.chosen ↔ discardedHalfspace e∉a.val.chosen :=
      a.val.opposite _ (edgeWall e).property
    have b' : (discardedHalfspace e)ᶜ∈b.val.chosen ↔ discardedHalfspace e∉b.val.chosen :=
      b.val.opposite _ (edgeWall e).property
    rw [←h a b,a',b']
    tauto

omit [Fintype L] in
theorem physical_wall_of_dual_cut_unique
    (U : Set G) (w z : PhysicalWall E)
    (h : dualCutMatchesPhysicalWall φ U w) (k : dualCutMatchesPhysicalWall φ U z)
    (used : ∃ x y,¬(U∈(x : Vertices seeds).val.chosen ↔ U∈(y : Vertices seeds).val.chosen)) :
    w=z := by
  obtain ⟨x,y,apart⟩ := used
  have separated := (h x y).mp apart
  have cover := convex_artin_collar_unit_path (X:=Y) (o:=o) (C:=Set.univ)
    (fun _ _ _ _ _ _=>Set.mem_univ _) (Set.mem_univ (φ x)) (Set.mem_univ (φ y))
  have changeEdge {p q : sites Y o} (route : Relation.ReflTransGen
      (fun u v=>u∈(Set.univ : Set (sites Y o)) ∧ v∈(Set.univ : Set (sites Y o)) ∧ (metric Y o).d u v=1) p q)
      (diff : developedArtinSign w p≠developedArtinSign w q) :
      ∃ u v,(metric Y o).d u v=1 ∧ developedArtinSign w u≠developedArtinSign w v := by
    induction route with
    | refl => exact (diff rfl).elim
    | @tail a b _ edge earlier =>
      by_cases same : developedArtinSign w a=developedArtinSign w b
      · exact earlier (fun read=>diff (read.trans same))
      · exact ⟨a,b,edge.2.2,same⟩
  obtain ⟨p,q,one,crossW⟩ := changeEdge cover separated
  obtain ⟨a,d,⟨first,last⟩|⟨first,last⟩⟩ := developed_metric_unit_is_native_edge one
  all_goals
    have aligned (u v : sites Y o) : developedArtinSign w u≠developedArtinSign w v ↔
        developedArtinSign z u≠developedArtinSign z v := by
      obtain ⟨s,rfl⟩ := φ.surjective u
      obtain ⟨t,rfl⟩ := φ.surjective v
      exact (h s t).symm.trans (k s t)
    have arrive : w∈physicalSeparators (developedArtinSign (X:=Y) (o:=o)) d.initial d.terminal := by
      change developedArtinSign w d.initial≠developedArtinSign w d.terminal
      rw [first,last]
      first | exact crossW | exact Ne.symm crossW
    have depart : z∈physicalSeparators (developedArtinSign (X:=Y) (o:=o)) d.initial d.terminal :=
      (aligned d.initial d.terminal).mp arrive
    rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge Y o)] at arrive depart
    exact (Set.mem_singleton_iff.mp arrive).trans (Set.mem_singleton_iff.mp depart).symm

include ir isometric in
theorem principal_halfspace_has_physical_wall (disc : Discrete seeds) (U : OrientedWalls seeds)
    (side : U.val.Nonempty) (other : U.valᶜ.Nonempty) :
    ∃! w : PhysicalWall E,dualCutMatchesPhysicalWall φ U.val w := by
  obtain ⟨x,y,e,atEdge⟩ := principal_wall_bank_nonempty_of_proper_halfspace disc U side other
  obtain ⟨w,hw⟩ := dual_edge_cut_matches_physical_wall ir φ isometric e
  change discardedHalfspace e=U.val at atEdge
  rw [atEdge] at hw
  refine ⟨w,hw,fun z hz=>physical_wall_of_dual_cut_unique φ U.val z w hz hw ⟨x,y,?_⟩⟩
  rw [←atEdge]
  exact fun h=>(discarded_mem_of_edge e).2 (h.mp (discarded_mem_of_edge e).1)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.principal_halfspace_has_physical_wall
