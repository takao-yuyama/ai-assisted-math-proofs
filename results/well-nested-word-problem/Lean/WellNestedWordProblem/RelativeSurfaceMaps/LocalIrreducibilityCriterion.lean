import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralTurnColors
import WNGraphPairFreeProductBasis
import WellNestedWordProblem.RelativeSurfaceMaps.RestrictedWhiteheadLinks
import WellNestedWordProblem.RelativeSurfaceMaps.MaximumSurfaceReduction

/-! Whitehead's criterion on the actual graph. The two colours from a
free product splitting cannot survive pruning along the physical links. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open Function WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefix

variable {I E J : Type} [Fintype I] {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J) (t : Choice G.src G.dst)

omit [Fintype I] in
private theorem split_colours
    (split : HasFreeSplitting (fun j => contract t (mark.word j))) :
    ∃ (F : Type) (_ : Finite F) (basis : FreeGroup (NonTree t) ≃* FreeGroup F) (side : F → Bool),
      (∃ x, side x = true) ∧ (∃ x, side x = false) ∧
      ∀ j, ∃ k : FreeGroup F, ∃ v : Bool,
        k⁻¹*basis (contractHom t (FreeGroup.mk (mark.word j)))*k ∈ sideSubgroup side v := by
  obtain ⟨A,B,groupA,groupB,nontrivialA,nontrivialB,splitBasis,ports⟩ := split
  let _ := groupA
  let _ := groupB
  let _ := nontrivialA
  let _ := nontrivialB
  obtain ⟨F,finite,basis,side,twoTrue,twoFalse,first,second⟩ :=
    basis_of_factors (MonoidHom.id (FreeGroup (NonTree t))) Function.injective_id splitBasis
  refine ⟨F,finite,basis,side,twoTrue,twoFalse,fun j => ?_⟩
  obtain ⟨k,where_⟩ := ports j
  let key := basis (splitBasis.symm k)
  have eq : basis (splitBasis.symm (k⁻¹ * splitBasis (eval (contract t (mark.word j))) * k)) =
      key⁻¹ * basis (contractHom t (FreeGroup.mk (mark.word j))) * key := by
    simp only [key,map_mul,map_inv,MulEquiv.symm_apply_apply,contractHom_read]
    rw [mk_eval]
  rcases where_ with ⟨a,hit⟩ | ⟨b,hit⟩
  · refine ⟨key,true,?_⟩
    rw [← eq,← hit]
    exact first a
  · refine ⟨key,false,?_⟩
    rw [← eq,← hit]
    exact second b

/-- Connected Whitehead links that remain connected after deleting a
dart rule out a free product decomposition relative to the circuits. -/
theorem nonsplit_of_locallyIrreducible (read : G.EdgesRead) (noBack : G.NoBacktracking)
    (links : ∀ v, let L := G.localPiece v
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b) :
    ¬ HasFreeSplitting (fun j => contract t (mark.word j)) := by
  classical
  intro split
  obtain ⟨F,finite,basis,side,⟨a,yes⟩,⟨b,no⟩,carried⟩ := mark.split_colours t split
  let _ := finite
  obtain ⟨N,stability⟩ := G.pathColor_stable t basis side
  let valid := G.basedWord t.tree.root
  let colour := G.pathColor t basis side
  have same := WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefix.constant_of_turns valid N colour (G.turnAt t.tree.root)
    (fun {_ _} good initial => G.basedWord_prefix t.tree.root good initial)
    (fun {_ _} good deep => pathColor_on_extension t basis side stability good deep)
    (G.turnAt_connects_forward t.tree.root read links)
    (mark.turnAt_same_color t basis side noBack carried N) (G.basedWord_nil t.tree.root)
  obtain ⟨u,traceU,redU,longU,colourU⟩ := G.pathColor_realizes t basis side N a
  obtain ⟨v,traceV,redV,longV,colourV⟩ := G.pathColor_realizes t basis side N b
  have balance := same u v ⟨redU,_,traceU⟩ ⟨redV,_,traceV⟩ longU longV
  have impossible := yes.symm.trans (colourU.symm.trans (balance.trans (colourV.trans no)))
  exact Bool.noConfusion impossible

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} [Fintype I] {w : Multiword I E} (M : Competitor w)
variable (positive : ∀ i, 0 < (w i).length) (c : M.Components)

/-- Every connected component of the actual competitor is relatively
indecomposable in the same basis used for the replacement argument. -/
theorem component_nonsplit (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)) :
    let _ := Classical.decEq (M.ComponentAlphabet c)
    ¬ HasFreeSplitting (fun j =>
      ((M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c) j).toWord) := by
  classical
  dsimp only
  let G := M.graph
  let S : Set G.V := {v | component G.src G.dst v = c}
  let H := G.connectedPart c
  let t := G.componentTree c
  let mark := G.componentMarking positive c
  have good (v : H.V) : let L := H.localPiece v
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b := by
    let e := (G.restrictLinkEquiv S (G.componentClosed c) v).symm
    exact ⟨e.uncut (M.links v.val).1,e.connected (M.links v.val).2⟩
  have unsplit := mark.nonsplit_of_locallyIrreducible t
    (G.restrict_edgesRead S (G.componentClosed c) M.edgesRead)
    (H.noBacktracking_of_reduced reduced) good
  intro split
  apply unsplit
  apply HasFreeSplitting.of_conjugate_equiv (MulEquiv.refl _) _ split
  intro j
  refine ⟨1,?_⟩
  simp only [MulEquiv.refl_apply, inv_one, mul_one, one_mul, ← mk_eval, FreeGroup.mk_toWord]
  exact mk_eval (contract t (mark.word j))

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.nonsplit_of_locallyIrreducible
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.component_nonsplit
