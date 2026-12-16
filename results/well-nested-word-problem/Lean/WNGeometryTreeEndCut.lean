import WNGeometryRootedPaths
import WNGeometryVoteDiscrepancy
import WNBassEdgeReps

/-! Pulling back the two sides of a tree edge along an orbit map gives
only finitely many changes across a fixed Cayley generator. In a one-ended
torsion-free group a nonidentity vertex stabilizer then forces a global
fixed vertex whenever all edge stabilizers are trivial. -/
namespace WNPlane.TreeAction

open Set SimpleGraph MullerSchupp.GroupTree
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G T V : Type} [Group G] {ev : T → G} {D : Rooted V}
variable (A : Action G V D)

private theorem finite_edge_preimage (free : WellNestedWordProblem.BassSerre.EdgeFree A)
    {e : Sym2 V} (he : e ∈ (graph D).edgeSet) (x y : V) :
    {g : G | Sym2.map (A.act g) e = s(x,y)}.Finite := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    have adj : D.Adj a b := he
    have finite (u v : V) : {g : G | A.act g a = u ∧ A.act g b = v}.Finite := by
      apply Set.Subsingleton.finite
      intro g hg k hk
      have gEq : A.act g a = u ∧ A.act g b = v := hg
      have kEq : A.act k a = u ∧ A.act k b = v := hk
      apply WellNestedWordProblem.BassSerre.edge_inj free ⟨a, b, adj⟩
      exact Edge.ext (gEq.1.trans kEq.1.symm) (gEq.2.trans kEq.2.symm)
    apply ((finite x y).union (finite y x)).subset
    intro g hg
    change s(A.act g a,A.act g b) = s(x,y) at hg
    exact Sym2.eq_iff.mp hg

theorem finite_tree_edge_changes (free : WellNestedWordProblem.BassSerre.EdgeFree A) (x y o : V) (s : G) :
    let B := (graph D).deleteEdges {s(x,y)}
    let S := {g : G | B.Reachable x (A.act g o)}
    {g : G | ¬ (g ∈ S ↔ g*s ∈ S)}.Finite := by
  classical
  intro B S
  let X := graph D
  obtain ⟨p⟩ := (is_tree D).connected o (A.act s o)
  let f (g : G) : X →g X := translate A g
  have crossing (g : G) (changeSide : ¬ (g ∈ S ↔ g*s ∈ S)) :
      s(x,y) ∈ (p.map (f g)).edges := by
    by_contra notEdge
    have reachable : B.Reachable (A.act g o) (A.act (g*s) o) := by
      rw [WellNestedWordProblem.BassSerre.act_mul A]
      exact ⟨(p.map (f g)).toDeleteEdge _ notEdge⟩
    exact changeSide ⟨fun left => left.trans reachable, fun right => right.trans reachable.symm⟩
  apply (p.edges.toFinset.finite_toSet.biUnion (fun e em =>
    finite_edge_preimage A free (p.edges_subset_edgeSet (List.mem_toFinset.mp em)) x y)).subset
  intro g hg
  have edge := crossing g hg
  rw [Walk.edges_map, List.mem_map] at edge
  obtain ⟨e, ep, eq⟩ := edge
  exact mem_iUnion₂.mpr ⟨e, List.mem_toFinset.mpr ep, eq⟩

theorem edge_free_stabilizer_fixes_all (m : Marking ev) (ends : OneEnded ev)
    (free : WellNestedWordProblem.BassSerre.EdgeFree A) {o : V} {g : G} (infinite : Function.Injective (fun n : ℤ => g^n))
    (fixed : A.act g o = o) : ∀ h : G, A.act h o = o := by
  classical
  intro h
  by_contra moved
  let X := graph D
  have tree := is_tree D
  obtain ⟨p, path, _⟩ := tree.connected.exists_path_of_dist o (A.act h o)
  have separates (q : V) (away : q ≠ o) (p : X.Walk o q) (path : p.IsPath) :
      ∃ w : V, ¬ (X.deleteEdges {s(o,w)}).Reachable o q := by
    cases p with
    | nil => exact (away rfl).elim
    | @cons _ w _ edge rest =>
      refine ⟨w, fun reach => ?_⟩
      have avoid : s(o,w) ∉ rest.edges :=
        fun mem => (Walk.cons_isPath_iff edge rest).mp path |>.2 (rest.fst_mem_support_of_mem_edges mem)
      have other : (X.deleteEdges {s(o,w)}).Reachable w q :=
        ⟨rest.toDeleteEdge _ avoid⟩
      have bridge : X.IsBridge s(o,w) := (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic) edge
      exact (isBridge_iff.mp bridge) (reach.trans other.symm)
  obtain ⟨w, side⟩ := separates _ moved p path
  let S := {k : G | (X.deleteEdges {s(o,w)}).Reachable o (A.act k o)}
  have powFixed (n : ℤ) : A.act (g^n) o = o :=
    (WNPlane.FreeFactors.Fix A o).zpow_mem (show g ∈ WNPlane.FreeFactors.Fix A o from fixed) n
  have left : S.Infinite := (Set.infinite_range_of_injective infinite).mono (by
    rintro _ ⟨i, rfl⟩
    change (X.deleteEdges {s(o,w)}).Reachable o (A.act (g^i) o)
    rw [powFixed])
  have right : Sᶜ.Infinite := (Set.infinite_range_of_injective
    (f := fun i : ℤ => h * g^i) (fun _ _ e => infinite (mul_left_cancel e))).mono (by
      rintro _ ⟨i, rfl⟩
      change ¬ (X.deleteEdges {s(o,w)}).Reachable o (A.act (h*g^i) o)
      simpa only [WellNestedWordProblem.BassSerre.act_mul A, powFixed] using side)
  obtain ⟨a, infinite⟩ := generator_discrepancies m ends S left right
  exact infinite (finite_tree_edge_changes A free o w o (ev a))

theorem one_ended_edge_free_vertex_free (m : Marking ev) (ends : OneEnded ev)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (free : WellNestedWordProblem.BassSerre.EdgeFree A)
    (moves : ∀ v, ∃ g, A.act g v ≠ v) (o : V) (g : G) (fixed : A.act g o = o) : g = 1 := by
  by_contra non
  have inf : Function.Injective (fun n : ℤ => g^n) :=
    injective_zpow_iff_not_isOfFinOrder.mpr (fun finite => non (tf g finite))
  obtain ⟨h, neq⟩ := moves o
  exact neq (edge_free_stabilizer_fixes_all A m ends free inf fixed h)

#print axioms finite_tree_edge_changes
#print axioms edge_free_stabilizer_fixes_all
#print axioms one_ended_edge_free_vertex_free

end WNPlane.TreeAction
