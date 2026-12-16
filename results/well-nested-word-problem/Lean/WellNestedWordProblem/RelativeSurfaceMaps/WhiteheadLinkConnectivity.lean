import WellNestedWordProblem.RelativeSurfaceMaps.TurnComponentPartition
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectionIsomorphism
import WellNestedWordProblem.RelativeSurfaceMaps.CircuitSplitting
import WellNestedWordProblem.RelativeSurfaceMaps.CircuitValence

/-! A disconnected Whitehead link creates an unused edge in a
rank-preserving unfolding. Relative indecomposability prevents it. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning

/-- The spanning-tree rank is determined by the physical Euler defect. -/
theorem basis_card_eq_of_defect {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}
    (t : Choice G.src G.dst) (s : Choice H.src H.dst)
    (defect : (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card G.E' : ℤ) - Nat.card G.V) :
    Nat.card (NonTree s) = Nat.card (NonTree t) := by
  let _ := Fintype.ofFinite G.V
  let _ := Fintype.ofFinite G.E'
  let _ := Fintype.ofFinite H.V
  let _ := Fintype.ofFinite H.E'
  have original := euler t
  have enlarged := euler s
  rw [← Nat.card_eq_fintype_card (α := G.V),← Nat.card_eq_fintype_card (α := G.E')] at original
  rw [← Nat.card_eq_fintype_card (α := H.V),← Nat.card_eq_fintype_card (α := H.E')] at enlarged
  change Nat.card (NonTree t) + Nat.card G.V = Nat.card G.E' + 1 at original
  change Nat.card (NonTree s) + Nat.card H.V = Nat.card H.E' + 1 at enlarged
  omega

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E J : Type} [Fintype I] [Fintype J]
variable {w : Multiword I E} {G : PeripheralGraph w} (mark : CircuitMarking G J)

/-- In a connected marked graph with every edge traversed and no
backtracking, a relatively indecomposable pair of rank at least two
has a connected Whitehead link at each vertex. -/
theorem localConnected_of_nonsplit (tree : Choice G.src G.dst)
    (rank : 2 ≤ Nat.card (NonTree tree)) (connected : (links G.src G.dst).Preconnected)
    (read : G.EdgesRead) (reduced : G.NoBacktracking)
    (unsplit : ¬ HasFreeSplitting (fun j => contract tree (mark.word j)))
    (v : G.V) (a b : G.Darts v) :
    (G.localPiece v).component a = (G.localPiece v).component b := by
  classical
  by_contra different
  let C := TurnPartition.byComponent a b
  let H := C.graph
  let P := C.projection
  have chain : Unfolding P := by
    simpa only [Projection.id_trans] using Unfolding.step C (Unfolding.refl C.graph)
  obtain ⟨f,_,_⟩ := a.property
  have visited : ∀ u : H.V, ∃ s, H.vertex s = u :=
    TurnPartition.component_vertices_visited a b different (G.vertices_visited read connected f.1)
  let _ := Fintype.ofFinite G.V
  let _ := Fintype.ofFinite G.E'
  let _ := Fintype.ofFinite H.V
  let _ := Fintype.ofFinite H.E'
  have leafless := H.graph_leafless (C.preserves_noBacktracking reduced) visited
  have upstairs : (links H.src H.dst).Preconnected :=
    fun u z => C.lift_reachable u z (connected _ _)
  obtain ⟨s,root⟩ := spanning H.src H.dst (some tree.tree.root) upstairs
  have upstairsRank : 2 ≤ Nat.card (NonTree s) :=
    (basis_card_eq_of_defect tree s C.graph_defect).symm ▸ rank
  let lifted := mark.lift P
  have upstairsUnsplit (t : Choice H.src H.dst) (common : t.tree.root = s.tree.root) :
      ¬ HasFreeSplitting (fun j => contract t (lifted.word j)) := by
    have base := common.trans root
    have based : tree.tree.root = P.vertexMap t.tree.root :=
      (congrArg P.vertexMap base).symm
    have bijective : Bijective (P.loopMap t.tree.root) := by
      rw [base]
      exact C.foldLoops_bijective tree.tree.root
    exact mark.lift_nonsplit chain tree t based bijective unsplit
  let extra : H.E' := none
  have count := all_twice_at s upstairsRank leafless lifted.word lifted.vertex lifted.trace upstairsUnsplit extra
  obtain ⟨u,_,_,passes,_⟩ := lifted.two_visits_of_sum extra count
  exact TurnPartition.component_extra_unread a b different u passes

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.localConnected_of_nonsplit
