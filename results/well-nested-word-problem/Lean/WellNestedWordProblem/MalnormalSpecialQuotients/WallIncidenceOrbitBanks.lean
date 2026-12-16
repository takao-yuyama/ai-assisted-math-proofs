import WellNestedWordProblem.MalnormalSpecialQuotients.AssembledTransverseWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! The vertices that carry a matched wall form a subtree.
Finite global orbits of local wall representatives give finite
orbits of this subtree under the assembled wall stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {V : Type} {X : SimpleGraph V} {W P : V → Type}
variable (F : WallMatches X W)

def wallVertices (w : GlobalWall F) : Set V :=
  {v | ∃ s : W v,F.globalWall v s=w}

private theorem matching_walk_stays_in_same_wall {x y : Σ v,W v} (same : F.connected x y) :
    ∃ p : X.Walk x.1 y.1,∀ z∈p.support,z∈wallVertices F (F.globalWall x.1 x.2) := by
  induction same with
  | rel a b r =>
    let q : X.Walk a.1 b.1 := .cons (F.edge r) .nil
    refine ⟨q,?_⟩
    intro v hv
    change v∈a.1::[b.1] at hv
    rcases List.mem_cons.mp hv with rfl|other
    · exact ⟨a.2,rfl⟩
    · have eq := List.mem_singleton.mp other
      subst v
      exact ⟨b.2,(global_wall_of_matching F r).symm⟩
  | refl a =>
    refine ⟨.nil,?_⟩
    intro v h
    have eq : v=a.1 := List.mem_singleton.mp h
    subst v
    exact ⟨a.2,rfl⟩
  | symm a b relate ih =>
    obtain ⟨p,inside⟩ := ih
    refine ⟨p.reverse,?_⟩
    intro v hv
    rw [Walk.support_reverse,List.mem_reverse] at hv
    have eq : F.globalWall a.1 a.2=F.globalWall b.1 b.2 := Quotient.sound relate
    exact eq ▸ inside v hv
  | trans a b c ab _ left right =>
    obtain ⟨p,start⟩ := left
    obtain ⟨r,finish⟩ := right
    refine ⟨p.append r,?_⟩
    intro v hv
    rw [Walk.support_append,List.mem_append] at hv
    rcases hv with h|h
    · exact start v h
    · have eq : F.globalWall a.1 a.2=F.globalWall b.1 b.2 := Quotient.sound ab
      exact eq.symm ▸ finish v (List.tail_subset _ h)

theorem wall_vertices_have_paths (w : GlobalWall F) :
    ∀ x∈wallVertices F w,∀ y∈wallVertices F w,
      ∃ p : X.Walk x y,p.IsPath ∧ ∀ z∈p.support,z∈wallVertices F w := by
  classical
  rintro x ⟨atX,left⟩ y ⟨atY,right⟩
  have conn : F.connected ⟨x,atX⟩ ⟨y,atY⟩ := Quotient.exact (left.trans right.symm)
  obtain ⟨p,inside⟩ := matching_walk_stays_in_same_wall F conn
  exact ⟨p.bypass,p.bypass_isPath,fun z hz=>left ▸ inside z (p.support_bypass_subset_support hz)⟩

variable {G : Type} [GroupLaw G] [MulAction G V]
variable (B : WallSideCharts (P:=P) F) (C : GroupWallCharts (G:=G) F B)

@[instance_reducible] def assembledWallGermAction : MulAction G (Σ v,W v) where
  smul g := wallChartMap F B (C.chart g)
  one_smul := C.wall_one
  mul_smul := C.wall_mul

theorem wall_vertices_have_stabilizer_orbit_bank
    (treeMoves : ∀ g v,(C.chart g).treeMap v=g • v)
    (finiteGerms : letI := assembledWallGermAction F B C
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Σ v,W v))) (w : GlobalWall F) :
    letI := assembledWallAction F B C
    HasOrbitBank (MulAction.stabilizer G w) (wallVertices F w) := by
  let _ := assembledWallGermAction F B C
  let _ := assembledWallAction F B C
  let f (x : Σ v,W v) := F.globalWall x.1 x.2
  have natural (g : G) (x : Σ v,W v) : f (g • x)=g • f x := rfl
  have chart (g : G) (x : Σ v,W v) : (g • x).1=g • x.1 := treeMoves g x.1
  have bank := equivariant_image_orbit_bank (equivariant_fiber_orbit_bank finiteGerms f natural w)
    (Sigma.fst : (Σ v,W v)→V) chart
  convert bank using 1
  ext v
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨⟨v,h⟩,eq,rfl⟩
  · rintro ⟨⟨u,h⟩,eq,atU⟩
    change u=v at atU
    subst u
    exact ⟨h,eq⟩

theorem wall_germ_stabilizer_eq_local_intersection (tree : X.IsTree)
    (treeMoves : ∀ g v,(C.chart g).treeMap v=g • v) (x : Σ v,W v) :
    letI := assembledWallGermAction F B C
    letI := assembledWallAction F B C
    MulAction.stabilizer G x=MulAction.stabilizer G x.1⊓MulAction.stabilizer G (F.globalWall x.1 x.2) := by
  let _ := assembledWallGermAction F B C
  let _ := assembledWallAction F B C
  ext g
  constructor
  · intro fix
    have same : g • x=x := fix
    exact ⟨(treeMoves g x.1).symm.trans (congrArg Sigma.fst same),congrArg (Quotient.mk F.wallSetoid) same⟩
  · rintro ⟨site,wall⟩
    have place : (g • x).1=x.1 := (treeMoves g x.1).trans site
    have read : F.globalWall (g • x).1 (g • x).2=F.globalWall x.1 x.2 := wall
    have eq (a b : Σ v,W v) (ha : a.1=b.1)
        (hw : F.globalWall a.1 a.2=F.globalWall b.1 b.2) : a=b := by
      obtain ⟨i,u⟩ := a
      obtain ⟨j,v⟩ := b
      dsimp at ha
      subst j
      exact congrArg (Sigma.mk i) (global_wall_injective_at_vertex F tree i hw)
    exact eq _ _ place read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.wall_vertices_have_stabilizer_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.wall_germ_stabilizer_eq_local_intersection
