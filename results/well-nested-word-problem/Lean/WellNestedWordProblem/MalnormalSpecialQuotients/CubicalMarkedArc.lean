import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalHullConvex

/-! Explicit shortest paths through an arbitrary prescribed point of
a graph interval, with distances between every pair of positions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem marked_arc {x u y:V seeds} (bt:Between x u y) :
    ∃(v:Nat→V seeds) (n p:Nat),v 0=x ∧ v n=y ∧ p≤n ∧ v p=u ∧
      (∀i,(dualGraph seeds).Reachable x (v i)) ∧
      (∀i j,i≤j→j≤n→(dualGraph seeds).dist (v i) (v j)=j-i) := by
  let X:=dualGraph seeds
  obtain ⟨left,ll⟩:=bt.1.exists_walk_length_eq_dist
  obtain ⟨right,rr⟩:=bt.2.1.exists_walk_length_eq_dist
  let p:=left.append right
  have len:p.length=X.dist x y:=by rw [SimpleGraph.Walk.length_append,ll,rr,bt.2.2]
  refine ⟨p.getVert,p.length,left.length,p.getVert_zero,p.getVert_length,?_,?_,fun i=>⟨p.take i⟩,?_⟩
  · change _≤(left.append right).length; simp
  · change (left.append right).getVert left.length=_
    simp [SimpleGraph.Walk.getVert_append']
  · intro i j ord valid
    have a:=SimpleGraph.dist_le (p.take i)
    have b:=SimpleGraph.dist_le (p.drop j)
    have c:=SimpleGraph.dist_le ((p.drop i).take (j-i))
    rw [p.take_length] at a
    rw [p.drop_length] at b
    rw [SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_getVert,Nat.add_sub_of_le ord] at c
    have ij:(dualGraph seeds).Reachable (p.getVert i) (p.getVert j):=(show _ from ⟨p.take i⟩ : (dualGraph seeds).Reachable x (p.getVert i)).symm.trans ⟨p.take j⟩
    have tr:=ij.dist_triangle_right x
    have tr':=(show (dualGraph seeds).Reachable (p.getVert j) y from ⟨p.drop j⟩).dist_triangle_right x
    dsimp only [X] at len
    omega

#print axioms marked_arc
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

