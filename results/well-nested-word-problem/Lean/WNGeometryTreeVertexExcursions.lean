import WNGeometryTreeCrossingCosets
import WNGeometryHalfspaces

/-! An excursion from a vertex stabilizer into a tree is cut
off by an adjacent edge of the tree, producing a pair of
crossings on the marked geodesic. -/
namespace WNPlane.TreeAction

open SimpleGraph MullerSchupp.GroupTree
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G T V : Type} [Group G] {ev : T→G} {D : Rooted V}
variable (A : Action G V D)

private theorem change_between (p : ℕ → Prop) (i j : ℕ) (le : i≤j) (diff : ¬(p i↔p j)) :
    ∃ k, i≤k ∧ k<j ∧ ¬(p k↔p (k+1)) := by
  induction j,le using Nat.le_induction with
  | base => exact (diff Iff.rfl).elim
  | succ j hj ih =>
    by_cases last : p j↔p (j+1)
    · obtain ⟨k,low,up,cut⟩ := ih (fun here => diff (here.trans last))
      exact ⟨k,low,by omega,cut⟩
    · exact ⟨j,hj,by omega,last⟩

private theorem adjacent_separating_edge {o q : V} (away : q≠o) :
    ∃ w, D.Adj o w ∧ ¬((graph D).deleteEdges {s(o,w)}).Reachable o q := by
  classical
  let X := graph D
  have tree := is_tree D
  obtain ⟨p,path,_⟩ := tree.connected.exists_path_of_dist o q
  cases p with
  | nil => exact (away rfl).elim
  | @cons _ w _ edge rest =>
    refine ⟨w,edge,fun reach => ?_⟩
    have avoid : s(o,w)∉rest.edges :=
      fun mem => (Walk.cons_isPath_iff edge rest).mp path |>.2 (rest.fst_mem_support_of_mem_edges mem)
    have other : (X.deleteEdges {s(o,w)}).Reachable w q := ⟨rest.toDeleteEdge _ avoid⟩
    have bridge : X.IsBridge s(o,w) := (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic) edge
    exact (isBridge_iff.mp bridge) (reach.trans other.symm)

/-- Any intermediate group element that moves the vertex is
between two changes across one edge incident to that vertex. -/
theorem two_crossings_around_moved_vertex (m : Marking ev) (o : V) (arc : Arc (wordDistance m))
    (first : A.act arc.first o=o) (last : A.act arc.last o=o) (i : ℕ) (hi : i≤arc.n)
    (moved : A.act (arc.v i) o≠o) :
    ∃ (v : V) (l r : ℕ) (s t : T), D.Adj o v ∧ l ≤ i ∧ i ≤ r ∧ r < arc.n ∧
      (¬(onTreeSide A o o v (arc.v l) ↔ onTreeSide A o o v (arc.v l*ev s))) ∧
      (¬(onTreeSide A o o v (arc.v r) ↔ onTreeSide A o o v (arc.v r*ev t))) := by
  obtain ⟨v,edge,away⟩ := adjacent_separating_edge (D := D) moved
  let side (k : ℕ) := onTreeSide A o o v (arc.v k)
  have left : side 0 := by
    change ((graph D).deleteEdges {s(o,v)}).Reachable o (A.act arc.first o)
    rw [first]
  have right : side arc.n := by
    change ((graph D).deleteEdges {s(o,v)}).Reachable o (A.act arc.last o)
    rw [last]
  obtain ⟨l,more,leftOf,firstCut⟩ := change_between side 0 i (by omega) (fun eq => away (eq.mp left))
  obtain ⟨r,rightOf,ltEnd,lastCut⟩ := change_between side i arc.n hi (fun eq => away (eq.mpr right))
  have next (k : ℕ) (hk : k<arc.n) : (wordDistance m).d (arc.v k) (arc.v (k+1))=1 := by
    rw [arc.iso k (k+1) (by omega) (by omega)]
    omega
  obtain ⟨s,readS⟩ := OrdinaryHyperbolicity.edge m _ _ (next l (by omega))
  obtain ⟨t,readT⟩ := OrdinaryHyperbolicity.edge m _ _ (next r ltEnd)
  exact ⟨v,l,r,s,t,edge,by omega,rightOf,ltEnd,by rwa [readS],by rwa [readT]⟩

end WNPlane.TreeAction

#print axioms WNPlane.TreeAction.two_crossings_around_moved_vertex
