import WellNestedWordProblem.RelativeSurfaceMaps.CircuitEnumeration
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralValence
import WellNestedWordProblem.RelativeSurfaceMaps.CoreAllEdges

/-! The marked peripheral multiplicity of an edge is its number of
visits. The relative free splitting obstruction thus gives Whitehead
valence at least two at every physical dart. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open Function WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open scoped BigOperators

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w} (mark : CircuitMarking G J)

private theorem use_ofFn {X : Type} [DecidableEq X] (e : X) (n : ℕ) (d : Fin n → Lit X) :
    use e (List.ofFn d) = ∑ k : Fin n, (if (d k).1 = e then 1 else 0) := by
  induction n with
  | zero => simp [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change (if (d 0).1 = e then 1 else 0) + use e (List.ofFn (d ∘ Fin.succ)) =
      (if (d 0).1 = e then 1 else 0) + ∑ k : Fin n, (if (d k.succ).1 = e then 1 else 0)
    rw [ih]
    rfl

theorem two_visits_of_sum [Fintype J] [DecidableEq G.E'] (e : G.E')
    (twice : 2 ≤ ∑ j, use e (mark.word j)) :
    ∃ s t : G.Visit, s ≠ t ∧ (G.dart s).1 = e ∧ (G.dart t).1 = e := by
  classical
  let Slot := Σ j, Fin (mark.length j)
  let hits : Finset Slot := Finset.univ.filter (fun p : Slot => (G.dart (mark.slots p)).1 = e)
  let atVisit (s : G.Visit) : ℕ := if (G.dart s).1 = e then 1 else 0
  let weight (p : Slot) : ℕ := atVisit (mark.slots p)
  have count : (∑ j, use e (mark.word j)) = hits.card := by
    calc
      _ = ∑ j, ∑ p : Fin (mark.length j), weight ⟨j,p⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        change use e (List.ofFn (fun p : Fin (mark.length j) =>
          G.dart (G.next^[p.val] (mark.start j)))) = _
        rw [use_ofFn]
        apply Finset.sum_congr rfl
        intro p _
        exact congrArg atVisit (mark.slot_eq j p).symm
      _ = ∑ p : Slot, weight p := (Fintype.sum_sigma weight).symm
      _ = hits.card := by simp [hits,weight,atVisit]
  rw [count] at twice
  obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp (show 1 < hits.card from twice)
  have visit_mem (p : Slot) (hp : p ∈ hits) : (G.dart (mark.slots p)).1 = e := by
    simpa only [hits,Finset.mem_filter,Finset.mem_univ,true_and] using hp
  exact ⟨mark.slots s,mark.slots t,fun eq => ne (mark.slots.injective eq),visit_mem s hs,visit_mem t ht⟩

/-- Relative indecomposability supplies the remaining valence
condition once the Whitehead cuts have been removed. -/
theorem uncut_of_nonsplit [Fintype I] [Fintype J] (tree : Choice G.src G.dst)
    (rank : 2 ≤ Nat.card (NonTree tree)) (connected : (links G.src G.dst).Preconnected)
    (covered : G.EdgesRead) (reduced : G.NoBacktracking)
    (unsplit : ∀ t : Choice G.src G.dst, t.tree.root = tree.tree.root →
      ¬ HasFreeSplitting (fun j => contract t (mark.word j)))
    (deletion : ∀ u, (G.localPiece u).DeletionConnected) :
    ∀ u, (G.localPiece u).Uncut := by
  classical
  let _ := Fintype.ofFinite G.V
  let _ := Fintype.ofFinite G.E'
  have hasEdge : Nonempty (NonTree tree) :=
    Finite.card_pos_iff.mp (lt_of_lt_of_le (by decide) rank)
  obtain ⟨⟨e,_⟩⟩ := hasEdge
  obtain ⟨start,_⟩ := covered e
  have leafless := G.graph_leafless reduced (G.vertices_visited covered connected start)
  apply G.local_uncut reduced _ deletion
  intro e
  exact mark.two_visits_of_sum e
    (all_twice_at tree rank leafless mark.word mark.vertex mark.trace unsplit e)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.two_visits_of_sum
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.uncut_of_nonsplit
