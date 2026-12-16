import WellNestedWordProblem.CubicalGeometry.LinkGerms
import WellNestedWordProblem.CubicalGeometry.LinkFiniteBalls
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalOrbits
import WellNestedWordProblem.CubicalGeometry.SheetPathDetection

/-! Finitely many cube orbits and finite vertex stabilizers give
finite lists of vertices, oriented edges and corners up to the
action. The corner list is made from actual pairs of adjacent edges. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
variable (disc : Discrete seeds)

private theorem singleton_good (x : Vertices seeds) : Good {x.val} := by
  classical
  refine ⟨⟨x.val,Finset.mem_singleton_self _,∅,by simp,?_,?_⟩,?_⟩
  · intro s sub
    have eq : s=∅ := Finset.subset_empty.mp sub
    subst s
    exact ⟨x.val,Finset.mem_singleton_self _,fun U => by simp [flipChoice]⟩
  · intro y mem
    have eq : y=x.val := Finset.mem_singleton.mp mem
    subst y
    exact ⟨∅,Finset.Subset.rfl,fun U => by simp [flipChoice]⟩
  · intro y mem
    rw [Finset.mem_singleton.mp mem]
    exact x.property

theorem finite_vertex_and_edge_orbit_pool (family : LocalFamily seeds) :
    letI := vertexAction disc
    ∃ R : Finset (Vertices seeds),
      (∀ x : Vertices seeds,∃ g : A,g • x∈R) ∧
      ∀ x y : Vertices seeds,(dualGraph seeds).Adj x.val y.val → ∃ g : A,g • x∈R ∧ g • y∈R := by
  let _ := vertexAction disc
  classical
  let pts := family.cells.biUnion id
  have actual {x : Orientation seeds} (mem : x∈pts) :
      (dualGraph seeds).Reachable (principal seeds 1) x := by
    obtain ⟨c,cells,h⟩ := Finset.mem_biUnion.mp mem
    exact (family.good c cells).2 x h
  let f : pts ↪ Vertices seeds :=
    ⟨fun x => ⟨x.val,actual x.property⟩, by
      intro a b e
      have valEq : a.val=b.val := congrArg (fun x : Vertices seeds => x.val) e
      exact Subtype.ext valEq⟩
  let R := pts.attach.map f
  have lifts {x : Vertices seeds} (inPts : x.val∈pts) : x∈R :=
    Finset.mem_map.mpr ⟨⟨x.val,inPts⟩,Finset.mem_attach _ _,rfl⟩
  refine ⟨R,?_ ,?_⟩
  · intro x
    obtain ⟨g,hit⟩ := family.cover {x.val} (singleton_good x)
    refine ⟨g,lifts ?_⟩
    exact Finset.mem_biUnion.mpr ⟨_,hit,Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)⟩
  · intro x y edge
    have good : Good {x.val,y.val} := ⟨edge_cell edge,by
      intro w mem
      rcases Finset.mem_insert.mp mem with rfl|last
      · exact x.property
      · obtain rfl := Finset.mem_singleton.mp last
        exact y.property⟩
    obtain ⟨g,hit⟩ := family.cover {x.val,y.val} good
    refine ⟨g,lifts ?_,lifts ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨_,hit,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)⟩
    · exact Finset.mem_biUnion.mpr ⟨_,hit,Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem finite_cubical_vertex_orbits (family : LocalFamily seeds) :
    letI := vertexAction disc
    Finite (Orbit A (Vertices seeds)) := by
  let _ := vertexAction disc
  obtain ⟨R,all,_⟩ := finite_vertex_and_edge_orbit_pool disc family
  apply Finite.of_surjective (fun x : R => point A x.val)
  rintro ⟨x⟩
  obtain ⟨g,h⟩ := all x
  exact ⟨⟨g • x,h⟩,orbit_move g x⟩


structure DualCorner (seeds : List (Set A)) where
  center : Vertices seeds
  left : Vertices seeds
  right : Vertices seeds
  toLeft : (dualGraph seeds).Adj center.val left.val
  toRight : (dualGraph seeds).Adj center.val right.val

def moveCorner (disc : Discrete seeds) (g : A) (c : DualCorner seeds) :
    DualCorner seeds := by
  let _ := vertexAction disc
  exact ⟨g • c.center,g • c.left,g • c.right,translate_edge g c.toLeft,translate_edge g c.toRight⟩

theorem finite_corner_orbit_pool (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc
      ∀ x : Vertices seeds,Finite (MulAction.stabilizer A x)) :
    ∃ I : Type, ∃ _ : Finite I, ∃ f : I→DualCorner seeds,
      ∀ c : DualCorner seeds,∃ g : A,∃ i,f i=moveCorner disc g c := by
  let _ := vertexAction disc
  classical
  obtain ⟨R,centres,edges⟩ := finite_vertex_and_edge_orbit_pool disc family
  let X := (principalGrading seeds).walkGraph
  let F := R ×ˢ R
  have localFinite (x : Vertices seeds) : {y | X.Adj x y}.Finite :=
    WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_neighbors X F (fun u v e => by
      obtain ⟨g,gu,gv⟩ := edges u v e
      exact ⟨g,Finset.mem_product.mpr ⟨gu,gv⟩⟩) x (stabs x)
  let Arm (x : R) := {y : Vertices seeds // X.Adj x.val y}
  let _ (x : R) : Finite (Arm x) := (localFinite x.val).to_subtype
  let Ports := Σ x : R, Arm x × Arm x
  let chart (i : Ports) : DualCorner seeds :=
    ⟨i.1.val,i.2.1.val,i.2.2.val,i.2.1.property,i.2.2.property⟩
  refine ⟨Ports,inferInstance,chart,?_⟩
  intro c
  obtain ⟨g,arrives⟩ := centres c.center
  exact ⟨g,⟨⟨g • c.center,arrives⟩,
    ⟨g • c.left,translate_edge g c.toLeft⟩,⟨g • c.right,translate_edge g c.toRight⟩⟩,rfl⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_corner_orbit_pool
