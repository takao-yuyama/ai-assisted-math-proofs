import WellNestedWordProblem.MalnormalSpecialQuotients.TreeWallSideGluing
import WellNestedWordProblem.CubicalGeometry.EquivariantWallSeeds

/-! The equivariant wall charts on a tree give discrete wall
seeds on the acting group. Finite orbits on vertices and on
their local walls suffice for finiteness of the seed list. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] {X : SimpleGraph V} {W P : V→Type}
variable (F : WallMatches X W) (B : WallSideCharts (P:=P) F)

structure GroupWallCharts where
  chart : G→WallChartTransport F B
  wall_one : ∀ w, wallChartMap F B (chart 1) w=w
  wall_mul : ∀ g h w, wallChartMap F B (chart (g*h)) w=
    wallChartMap F B (chart g) (wallChartMap F B (chart h) w)
  site_one : ∀ v, siteChartMap F B (chart 1) v=v
  site_mul : ∀ g h v, siteChartMap F B (chart (g*h)) v=
    siteChartMap F B (chart g) (siteChartMap F B (chart h) v)

variable (C : GroupWallCharts (G:=G) F B)

@[instance_reducible] def assembledSiteAction : MulAction G (Σ v, P v) where
  smul g := siteChartMap F B (C.chart g)
  one_smul := C.site_one
  mul_smul := C.site_mul

@[instance_reducible] def assembledWallAction : MulAction G (GlobalWall F) where
  smul g := globalWallChartMap F B (C.chart g)
  one_smul := by
    intro w
    induction w using Quotient.inductionOn with
    | _ v => exact congrArg (Quotient.mk F.wallSetoid) (C.wall_one v)
  mul_smul := by
    intro g h w
    induction w using Quotient.inductionOn with
    | _ v => exact congrArg (Quotient.mk F.wallSetoid) (C.wall_mul g h v)

theorem assembled_walls_are_equivariant (tree : X.IsTree) (g : G) (w : GlobalWall F) (v : Σ t, P t) :
    gluedSide F B tree (globalWallChartMap F B (C.chart g) w)
      (siteChartMap F B (C.chart g) v)=gluedSide F B tree w v :=
  glued_side_respects_chart F B tree (C.chart g) w v

theorem finite_orbit_representatives_for_assembled_walls
    (vertices : List V) (meet : ∀ v, ∃ u∈vertices, ∃ g : G, (C.chart g).treeMap u=v)
    (native : ∀ v, List (W v))
    (covers : ∀ v (w : W v), ∃ z∈native v, ∃ g : G,
      wallChartMap F B (C.chart g) ⟨v,z⟩=⟨v,w⟩) :
    ∃ walls : List (GlobalWall F), ∀ w : GlobalWall F, ∃ z∈walls, ∃ g : G,
      w=globalWallChartMap F B (C.chart g) z := by
  let family (v : V) := (native v).map (F.globalWall v)
  refine ⟨vertices.flatMap family,?_⟩
  intro w
  induction w using Quotient.inductionOn with
  | _ x =>
    obtain ⟨v,w⟩ := x
    obtain ⟨u,mem,g,rfl⟩ := meet v
    obtain ⟨seed,rfl⟩ := ((C.chart g).wallMap u).surjective w
    obtain ⟨local_,nativeMem,h,data⟩ := covers u seed
    refine ⟨F.globalWall u local_,List.mem_flatMap.mpr ⟨u,mem,List.mem_map.mpr ⟨local_,nativeMem,rfl⟩⟩,g*h,?_⟩
    change Quotient.mk F.wallSetoid (wallChartMap F B (C.chart g) ⟨u,seed⟩)=
      Quotient.mk F.wallSetoid (wallChartMap F B (C.chart (g*h)) ⟨u,local_⟩)
    rw [C.wall_mul,data]

theorem glued_tree_wall_seeds (tree : X.IsTree) (base : Σ v, P v)
    (local_finite : ∀ v (x y : P v), {w : W v | B.sign v w x≠B.sign v w y}.Finite)
    (vertices : List V) (meet : ∀ v, ∃ u∈vertices, ∃ g : G, (C.chart g).treeMap u=v)
    (native : ∀ v, List (W v))
    (covers : ∀ v (w : W v), ∃ z∈native v, ∃ g : G,
      wallChartMap F B (C.chart g) ⟨v,z⟩=⟨v,w⟩) :
    letI := assembledSiteAction F B C
    ∃ seeds : List (Set G), Walls.CubicalCenter.Discrete seeds ∧
      ∀ w : GlobalWall F, Walls.pulledSide (G:=G) (gluedSide F B tree) base w∈Walls.orbits seeds := by
  let _ := assembledSiteAction F B C
  let _ := assembledWallAction F B C
  obtain ⟨reps,all⟩ := finite_orbit_representatives_for_assembled_walls F B C vertices meet native covers
  let side := gluedSide F B tree
  have natural := assembled_walls_are_equivariant F B C tree
  exact ⟨reps.map (WellNestedWordProblem.Geometry.Walls.pulledSide (G:=G) side base),
    WellNestedWordProblem.Geometry.Walls.equivariant_wall_orbits_yield_discrete_seeds side base reps natural
      (separating_glued_walls_finite F B tree local_finite),
    WellNestedWordProblem.Geometry.Walls.pulled_side_occurs_in_seed_orbits side base reps all natural⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.glued_tree_wall_seeds
