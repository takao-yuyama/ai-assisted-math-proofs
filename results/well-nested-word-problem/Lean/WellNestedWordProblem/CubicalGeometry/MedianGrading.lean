import WellNestedWordProblem.CubicalGeometry.SquarePaths
import WNGeometryCubicalAction

/-! The actual principal component of the dual cube graph has the
graded diamond property, by its wall median. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

def Vertices (seeds : List (Set G)) := {v : Orientation seeds // (dualGraph seeds).Reachable (principal seeds 1) v}

noncomputable def height (v : Vertices seeds) := (dualGraph seeds).dist (principal seeds 1) v.val

private theorem symmetry (u v : Orientation seeds) : (dualGraph seeds).dist u v=(dualGraph seeds).dist v u := SimpleGraph.dist_comm

theorem adjacent_heights {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
    height x+1=height y ∨ height y+1=height x := by
  let o := principal seeds 1
  let H := dualGraph seeds
  obtain ⟨d,⟨a,b,c⟩,_⟩ := median o x.val y.val x.property e.reachable
  have bx := b.2.2
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at bx
  rcases (show (dualGraph seeds).dist x.val d=0 ∨ (dualGraph seeds).dist d y.val=0 by omega) with ex|ey
  · have eq := b.1.dist_eq_zero_iff.mp ex
    subst d
    have rev := c.2.2
    rw [symmetry y.val x.val,SimpleGraph.dist_eq_one_iff_adj.mpr e,
      symmetry x.val o,symmetry y.val o] at rev
    exact Or.inl ((Nat.add_comm ..).trans rev)
  · have eq := b.2.1.dist_eq_zero_iff.mp ey
    subst d
    have go := a.2.2
    rw [symmetry y.val x.val,SimpleGraph.dist_eq_one_iff_adj.mpr e] at go
    exact Or.inr go

theorem vertex_down (v : Vertices seeds) (nz : height v≠0) :
    ∃u : Vertices seeds,(dualGraph seeds).Adj u.val v.val ∧ height u+1=height v := by
  let o := principal seeds 1
  let H := dualGraph seeds
  have available := v.property.symm
  obtain ⟨p,len⟩ := available.exists_walk_length_eq_dist
  have hn : p.length≠0 := by rw [len,SimpleGraph.dist_comm]; exact nz
  have e : H.Adj v.val (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i:=0) (Nat.pos_of_ne_zero hn)
  let u : Vertices seeds := ⟨p.getVert 1,v.property.trans e.reachable⟩
  have upper := SimpleGraph.dist_le (p.drop 1)
  rw [p.drop_length,SimpleGraph.dist_comm] at upper
  have cmp := adjacent_heights (x:=v) (y:=u) e
  have rev : p.length=height v := len.trans SimpleGraph.dist_comm
  change height u≤p.length-1 at upper
  exact ⟨u,e.symm,by omega⟩

theorem vertex_diamond {y x z : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val)
    (g : (dualGraph seeds).Adj z.val y.val) (ix : height x+1=height y) (iz : height z+1=height y) (ne : x≠z) :
    ∃d : Vertices seeds,(dualGraph seeds).Adj d.val x.val ∧ (dualGraph seeds).Adj d.val z.val ∧ height d+1=height x := by
  let o := principal seeds 1
  let H := dualGraph seeds
  have xy := SimpleGraph.dist_eq_one_iff_adj.mpr e
  have yz := SimpleGraph.dist_eq_one_iff_adj.mpr g.symm
  have short := e.reachable.dist_triangle_left z.val
  have far : 1<H.dist x.val z.val := (e.reachable.trans g.symm.reachable).one_lt_dist_of_ne_of_not_adj
    (fun eq => ne (Subtype.ext eq)) (fun edge => by have close := adjacent_heights (x:=x) (y:=z) edge; omega)
  have two : H.dist x.val z.val=2 := by change (dualGraph seeds).dist x.val z.val=2; change 1<(dualGraph seeds).dist x.val z.val at far; omega
  obtain ⟨d,⟨a,b,c⟩,_⟩ := median o x.val z.val x.property (e.reachable.trans g.symm.reachable)
  let w : Vertices seeds := ⟨d,a.1⟩
  have s1 := a.2.2
  have s2 := b.2.2
  have s3 := c.2.2
  rw [symmetry z.val d,symmetry d o,symmetry z.val o] at s3
  rw [symmetry x.val d] at s2
  change H.dist d x.val+H.dist d z.val=H.dist x.val z.val at s2
  change height w+H.dist d x.val=height x at s1
  change H.dist d z.val+height w=height z at s3
  exact ⟨w,SimpleGraph.dist_eq_one_iff_adj.mp (by change H.dist d x.val=1; omega),
    SimpleGraph.dist_eq_one_iff_adj.mp (by change H.dist d z.val=1; omega),by omega⟩

noncomputable def principalGrading (seeds : List (Set G)) : WellNestedWordProblem.CubicalGeometry.SquarePaths.Graded (Vertices seeds) where
  edge x y := (dualGraph seeds).Adj x.val y.val
  symm h := h.symm
  level := height
  layers := adjacent_heights
  down := vertex_down
  diamond := vertex_diamond

#print axioms principalGrading
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
