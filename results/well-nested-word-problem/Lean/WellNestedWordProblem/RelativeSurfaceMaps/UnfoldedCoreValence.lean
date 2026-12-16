import WellNestedWordProblem.RelativeSurfaceMaps.CircuitSplitting
import WellNestedWordProblem.RelativeSurfaceMaps.CoreCircuitMarking
import WellNestedWordProblem.RelativeSurfaceMaps.CircuitValence

/-! Apply the relative transport and the valence obstruction to a
prescribed Schreier core. Every local piece after unfolding satisfies
the incidence conditions of the maximality comparison. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I J A E : Type} {target : I → FreeGroup E} {rim : J → FreeGroup A}
variable {f : Hom target rim} {word : I → Word E} {M : CoreModel f.hom.range}
variable (T : PhaseTracks f word M)

/-- A relative irreducible marked core admits an unfolding with
uncut Whitehead pieces and unchanged defect and turn census. -/
theorem unfold_uncut [Fintype I] [Fintype J] [Fintype A] [Nontrivial A]
    [DecidableEq A] [DecidableEq E]
    (reads : ∀ i, FreeGroup.mk (word i) = target i) (live : ∀ i, ¬ IsOfFinOrder (target i))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ [])
    (irreducible : ¬ HasFreeSplitting (fun j => (rim j).toWord))
    (leafless : ∀ v, 2 ≤ WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.degree M.src M.dst v) :
    ∃ H : PeripheralGraph word, ∃ P : Projection H (T.circuitGraph reads live),
      Unfolding P ∧ P.PreservesLoops ∧ H.EdgesRead ∧ (∀ v, (H.localPiece v).Uncut) ∧
      (∀ d : Tag word, Nat.card {v : H.V // d ∈ H.used v} =
        Nat.card {v : (T.circuitGraph reads live).V // d ∈ (T.circuitGraph reads live).used v}) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card M.E : ℤ) - Nat.card M.V := by
  classical
  let G := T.circuitGraph reads live
  let mark := T.circuitMarking reads live nonempty
  have covered : G.EdgesRead := T.every_edge_read reads irreducible leafless
  obtain ⟨H,P,chain,loops,used,deletion,counts,χ⟩ := G.unfold_with_basing covered
  have connected : (links H.src H.dst).Preconnected :=
    fun v u => chain.lift_reachable v u (core_preconnected M _ _)
  obtain ⟨b,place,bij⟩ := loops M.tree.tree.root
  obtain ⟨s,isRoot⟩ := spanning H.src H.dst b connected
  have oldNonsplit : ¬ HasFreeSplitting (fun j => contract M.tree (mark.word j)) := by
    simp_rw [show ∀ j, mark.word j = T.edges j from T.circuit_word reads live nonempty]
    exact T.contracted_nonsplit reads irreducible M.tree rfl
  have nonsplit (u : Choice H.src H.dst) (root : u.tree.root = s.tree.root) :
      ¬ HasFreeSplitting (fun j => contract u ((mark.lift P).word j)) := by
    have at_b := root.trans isRoot
    have compatible : M.tree.tree.root = P.vertexMap u.tree.root :=
      ((congrArg P.vertexMap at_b).trans place).symm
    have bij' : Function.Bijective (P.loopMap u.tree.root) := by
      rw [at_b]
      exact bij
    exact mark.lift_nonsplit chain M.tree u compatible bij' oldNonsplit
  let _ := Fintype.ofFinite M.V
  let _ := Fintype.ofFinite M.E
  let _ := Fintype.ofFinite H.V
  let _ := Fintype.ofFinite H.E'
  have rankOld : 2 ≤ Nat.card (NonTree M.tree) := by
    rw [core_free_rank f M]
    exact Finite.one_lt_card
  have rank : 2 ≤ Nat.card (NonTree s) := by
    have oldEuler := euler M.tree
    have newEuler := euler s
    rw [← Nat.card_eq_fintype_card (α := M.V), ← Nat.card_eq_fintype_card (α := M.E)] at oldEuler
    rw [← Nat.card_eq_fintype_card (α := H.V), ← Nat.card_eq_fintype_card (α := H.E')] at newEuler
    change Nat.card (NonTree M.tree) + Nat.card M.V = Nat.card M.E + 1 at oldEuler
    change Nat.card (NonTree s) + Nat.card H.V = Nat.card H.E' + 1 at newEuler
    change (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card M.E : ℤ) - Nat.card M.V at χ
    omega
  have uncut := (mark.lift P).uncut_of_nonsplit s rank connected used
    (H.noBacktracking_of_reduced reduced) nonsplit deletion
  exact ⟨H,P,chain,loops,used,uncut,counts,χ⟩

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.unfold_uncut
