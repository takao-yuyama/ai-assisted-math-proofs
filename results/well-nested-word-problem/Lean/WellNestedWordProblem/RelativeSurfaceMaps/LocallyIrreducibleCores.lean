import WellNestedWordProblem.RelativeSurfaceMaps.WhiteheadLinkConnectivity
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedBasepoints
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedCoreValence

/-! The unfolded representatives of the irreducible free pairs have
connected, cut-free Whitehead links. All peripheral counts are retained. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E J : Type} [Fintype I] [Fintype J]
variable {w : Multiword I E} {G : PeripheralGraph w} (mark : CircuitMarking G J)

/-- The converse to Whitehead's lemma for a connected marked graph
of rank at least two with a cyclically reduced peripheral multicycle. -/
theorem unfold_locallyIrreducible (tree : Choice G.src G.dst)
    (rank : 2 ≤ Nat.card (NonTree tree)) (connected : (links G.src G.dst).Preconnected)
    (read : G.EdgesRead) (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (unsplit : ¬ HasFreeSplitting (fun j => contract tree (mark.word j))) :
    ∃ H : PeripheralGraph w, ∃ P : Projection H G,
      Unfolding P ∧ H.EdgesRead ∧ (∀ v, ∃ s, H.vertex s = v) ∧
      (∀ v, let L := H.localPiece v
        L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b) ∧
      (∀ d : Tag w, Nat.card {v : H.V // d ∈ H.used v} = Nat.card {v : G.V // d ∈ G.used v}) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card G.E' : ℤ) - Nat.card G.V := by
  classical
  obtain ⟨H,P,chain,used,deletion,counts,defect⟩ := G.unfold_with_phase_counts read
  have upstairs : (links H.src H.dst).Preconnected :=
    fun u v => chain.lift_reachable u v (connected _ _)
  obtain ⟨base,atBase,_⟩ := chain.preservesLoops tree.tree.root
  obtain ⟨t,isRoot⟩ := spanning H.src H.dst base upstairs
  have rank' : 2 ≤ Nat.card (NonTree t) := (basis_card_eq_of_defect tree t defect).symm ▸ rank
  let lifted := mark.lift P
  have liftedUnsplit (s : Choice H.src H.dst) (root : s.tree.root = t.tree.root) :
      ¬ HasFreeSplitting (fun j => contract s (lifted.word j)) := by
    have compatible := ((congrArg P.vertexMap (root.trans isRoot)).trans atBase).symm
    exact mark.lift_nonsplit chain tree s compatible (chain.loopMap_bijective _) unsplit
  have live : Nonempty (NonTree t) := Finite.card_pos_iff.mp (lt_of_lt_of_le (by decide) rank')
  obtain ⟨⟨e,_⟩⟩ := live
  obtain ⟨start,_⟩ := used e
  have noBack := H.noBacktracking_of_reduced reduced
  have uncut := lifted.uncut_of_nonsplit t rank' upstairs used noBack liftedUnsplit deletion
  exact ⟨H,P,chain,used,H.vertices_visited used upstairs start,
    fun v => ⟨uncut v,lifted.localConnected_of_nonsplit t rank' upstairs used noBack (liftedUnsplit t rfl) v⟩,
    counts,defect⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I J A E : Type} {target : I → FreeGroup E} {rim : J → FreeGroup A}
variable {f : Hom target rim} {word : I → Word E} {M : CoreModel f.hom.range}
variable (T : PhaseTracks f word M)

/-- The actual peripheral words in the prescribed Schreier core
admit locally irreducible representatives with their original degree. -/
theorem unfold_locallyIrreducible [Fintype I] [Fintype J] [Fintype A] [Nontrivial A]
    [DecidableEq A] [DecidableEq E]
    (reads : ∀ i, FreeGroup.mk (word i) = target i) (live : ∀ i, ¬ IsOfFinOrder (target i))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ [])
    (irreducible : ¬ HasFreeSplitting (fun j => (rim j).toWord))
    (leafless : ∀ v, 2 ≤ WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.degree M.src M.dst v) :
    ∃ H : PeripheralGraph word, ∃ P : Projection H (T.circuitGraph reads live),
      Unfolding P ∧ H.EdgesRead ∧ (∀ v, ∃ s, H.vertex s = v) ∧
      (∀ v, let L := H.localPiece v
        L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b) ∧
      (∀ d : Tag word, Nat.card {v : H.V // d ∈ H.used v} =
        Nat.card {v : (T.circuitGraph reads live).V // d ∈ (T.circuitGraph reads live).used v}) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card M.E : ℤ) - Nat.card M.V := by
  let mark := T.circuitMarking reads live nonempty
  have unsplit : ¬ HasFreeSplitting (fun j => contract M.tree (mark.word j)) := by
    simp_rw [show ∀ j, mark.word j = T.edges j from T.circuit_word reads live nonempty]
    exact T.contracted_nonsplit reads irreducible M.tree rfl
  have rank : 2 ≤ Nat.card (NonTree M.tree) := by
    rw [core_free_rank f M]
    exact Finite.one_lt_card
  exact mark.unfold_locallyIrreducible M.tree rank (core_preconnected M)
    (T.every_edge_read reads irreducible leafless) reduced unsplit

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.unfold_locallyIrreducible
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.unfold_locallyIrreducible
