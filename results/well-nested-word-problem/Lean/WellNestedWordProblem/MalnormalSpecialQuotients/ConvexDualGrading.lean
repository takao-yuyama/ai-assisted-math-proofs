import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseDualChambers

/-! A convex part of a principal dual graph retains the square
grading with its origin at any vertex of the part. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable {S : Set (Vertices seeds)} (cv : Convex (regionDistance (principal seeds 1)) S) (o : S)

private def depthFrom (v : Vertices seeds) := (dualGraph seeds).dist o.val.val v.val

private theorem dual_dist_symm (a b : Orientation seeds) :
    (dualGraph seeds).dist a b=(dualGraph seeds).dist b a := SimpleGraph.dist_comm

private theorem depths_of_adjacent {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
    depthFrom o x+1=depthFrom o y ∨ depthFrom o y+1=depthFrom o x := by
  let H := dualGraph seeds
  obtain ⟨d,⟨a,b,c⟩,_⟩ := median o.val.val x.val y.val (o.val.property.symm.trans x.property) e.reachable
  have bx := b.2.2
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at bx
  change H.dist x.val d+H.dist d y.val=1 at bx
  rcases (show H.dist x.val d=0 ∨ H.dist d y.val=0 by omega) with ex|ey
  · have eq := b.1.dist_eq_zero_iff.mp ex
    subst d
    have rev := c.2.2
    rw [dual_dist_symm y.val x.val,SimpleGraph.dist_eq_one_iff_adj.mpr e,
      dual_dist_symm x.val o.val.val,dual_dist_symm y.val o.val.val] at rev
    exact Or.inl ((Nat.add_comm ..).trans rev)
  · have eq := b.2.1.dist_eq_zero_iff.mp ey
    subst d
    have go := a.2.2
    rw [dual_dist_symm y.val x.val,SimpleGraph.dist_eq_one_iff_adj.mpr e] at go
    exact Or.inr go

include cv in
private theorem depth_descends (v : S) (nz : depthFrom o v.val≠0) :
    ∃ u : S,(dualGraph seeds).Adj u.val.val v.val.val ∧ depthFrom o u.val+1=depthFrom o v.val := by
  let H := dualGraph seeds
  have link : H.Reachable v.val.val o.val.val := v.val.property.symm.trans o.val.property
  obtain ⟨p,len⟩ := link.exists_walk_length_eq_dist
  have hn : p.length≠0 := by
    rw [len,SimpleGraph.dist_comm]
    exact nz
  have edge : H.Adj v.val.val (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i:=0) (Nat.pos_of_ne_zero hn)
  let u : Vertices seeds := ⟨p.getVert 1,v.val.property.trans edge.reachable⟩
  have upper := SimpleGraph.dist_le (p.drop 1)
  rw [p.drop_length,SimpleGraph.dist_comm] at upper
  change depthFrom o u≤p.length-1 at upper
  have cmp := depths_of_adjacent o (x:=v.val) (y:=u) edge
  have rev : p.length=depthFrom o v.val := len.trans SimpleGraph.dist_comm
  have one : depthFrom o u+1=depthFrom o v.val := by omega
  have member : u∈S := cv o.val o.property v.val v.property u (by
    change depthFrom o u+H.dist u.val v.val.val=depthFrom o v.val
    rwa [SimpleGraph.dist_eq_one_iff_adj.mpr edge.symm])
  exact ⟨⟨u,member⟩,edge.symm,one⟩

include cv in
private theorem depth_diamond {y x z : S} (e : (dualGraph seeds).Adj x.val.val y.val.val)
    (g : (dualGraph seeds).Adj z.val.val y.val.val) (ix : depthFrom o x.val+1=depthFrom o y.val)
    (iz : depthFrom o z.val+1=depthFrom o y.val) (ne : x≠z) :
    ∃ d : S,(dualGraph seeds).Adj d.val.val x.val.val ∧ (dualGraph seeds).Adj d.val.val z.val.val ∧
      depthFrom o d.val+1=depthFrom o x.val := by
  let H := dualGraph seeds
  have xy := SimpleGraph.dist_eq_one_iff_adj.mpr e
  have yz := SimpleGraph.dist_eq_one_iff_adj.mpr g.symm
  have short := e.reachable.dist_triangle_left z.val.val
  have far : 1<H.dist x.val.val z.val.val := (e.reachable.trans g.symm.reachable).one_lt_dist_of_ne_of_not_adj
    (fun eq => ne (Subtype.ext (Subtype.ext eq)))
    (fun edge => by have close := depths_of_adjacent o (x:=x.val) (y:=z.val) edge; omega)
  have two : H.dist x.val.val z.val.val=2 := by
    change (dualGraph seeds).dist x.val.val z.val.val=2
    change 1<(dualGraph seeds).dist x.val.val z.val.val at far
    omega
  obtain ⟨d,⟨a,b,c⟩,_⟩ := median o.val.val x.val.val z.val.val
    (o.val.property.symm.trans x.val.property) (e.reachable.trans g.symm.reachable)
  let u : Vertices seeds := ⟨d,o.val.property.trans a.1⟩
  have member : u∈S := cv x.val x.property z.val z.property u b.2.2
  have s1 := a.2.2
  have s2 := b.2.2
  have s3 := c.2.2
  rw [dual_dist_symm z.val.val d,dual_dist_symm d o.val.val,
    dual_dist_symm z.val.val o.val.val] at s3
  rw [dual_dist_symm x.val.val d] at s2
  change H.dist d x.val.val+H.dist d z.val.val=H.dist x.val.val z.val.val at s2
  change depthFrom o u+H.dist d x.val.val=depthFrom o x.val at s1
  change H.dist d z.val.val+depthFrom o u=depthFrom o z.val at s3
  exact ⟨⟨u,member⟩,SimpleGraph.dist_eq_one_iff_adj.mp (by change H.dist d x.val.val=1; omega),
    SimpleGraph.dist_eq_one_iff_adj.mp (by change H.dist d z.val.val=1; omega),by change depthFrom o u+1=depthFrom o x.val; omega⟩

def convexDualGrading : Graded S where
  edge x y := (dualGraph seeds).Adj x.val.val y.val.val
  symm e := e.symm
  level x := depthFrom o x.val
  layers := depths_of_adjacent o
  down := depth_descends cv o
  diamond := depth_diamond cv o

theorem convex_dual_zero : (convexDualGrading cv o).level o=0 :=
  SimpleGraph.dist_self

theorem convex_dual_root (v : S) (zero : (convexDualGrading cv o).level v=0) : v=o :=
  Subtype.ext (Subtype.ext ((o.val.property.symm.trans v.val.property).dist_eq_zero_iff.mp zero).symm)

include cv in
theorem convex_dual_crossing_corner {x y z : S}
    (xy : (dualGraph seeds).Adj x.val.val y.val.val) (xz : (dualGraph seeds).Adj x.val.val z.val.val)
    (cross : WallCrosses (edgeWall xy) (edgeWall xz)) :
    ∃ w : S,(dualGraph seeds).Adj y.val.val w.val.val ∧ (dualGraph seeds).Adj z.val.val w.val.val ∧ x≠w := by
  obtain ⟨w,yw,zw,diag⟩ := walls_at_corner_fill_if_crossing xy xz cross
  have distinct : y.val≠z.val := by
    intro eq
    have same : edgeWall xy=edgeWall xz := by
      have yz : y=z := Subtype.ext eq
      subst z
      rfl
    rw [same] at cross
    obtain ⟨a,ha,hna⟩ := cross.2.1
    exact hna ha
  have far : ¬(dualGraph seeds).Adj y.val.val z.val.val := by
    intro near
    have a := adjacent_heights xy
    have b := adjacent_heights xz
    have c := adjacent_heights near
    omega
  have link := xy.symm.reachable.trans xz.reachable
  have upper := xy.symm.reachable.dist_triangle_left z.val.val
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr xy.symm,SimpleGraph.dist_eq_one_iff_adj.mpr xz] at upper
  have lower := link.one_lt_dist_of_ne_of_not_adj (fun eq=>distinct (Subtype.ext eq)) far
  have dist : (dualGraph seeds).dist y.val.val z.val.val=2 := by omega
  have within : w∈S := cv y.val y.property z.val z.property w (by
    change (dualGraph seeds).dist y.val.val w.val+(dualGraph seeds).dist w.val z.val.val=
      (dualGraph seeds).dist y.val.val z.val.val
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr yw,SimpleGraph.dist_eq_one_iff_adj.mpr zw.symm,dist])
  exact ⟨⟨w,within⟩,yw,zw,fun eq=>diag (congrArg Subtype.val eq)⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.convex_dual_crossing_corner
