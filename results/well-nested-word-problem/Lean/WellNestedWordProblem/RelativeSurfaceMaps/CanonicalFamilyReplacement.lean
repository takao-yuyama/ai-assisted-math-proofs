import WellNestedWordProblem.RelativeSurfaceMaps.ReducedCircuitMarks
import WellNestedWordProblem.RelativeSurfaceMaps.CompetitorFreeBases
import WellNestedWordProblem.RelativeSurfaceMaps.SplitWhiteheadWedge

/-! Use the actual marked circuits and the spanning-tree basis of a
factor as input to the graph replacement. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J) (t : Choice G.src G.dst)

/-- The peripheral loop written in the free coordinates supplied by
the spanning tree. -/
noncomputable def basisTarget (j : J) : FreeGroup (NonTree t) :=
  eval (contract t (mark.word j))

theorem basisTarget_reads (j : J) :
    G.loopBasis t rfl (mark.basisTarget t j) = mark.basedTarget t j := rfl

/-- A nonempty cyclically reduced circuit gives a nontrivial element
in the basis of its graph, regardless of the size of that basis. -/
theorem basisTarget_nontrivial (j : J) (reduced : FreeGroup.IsCyclicallyReduced (mark.word j))
    (nonempty : mark.word j ≠ []) : mark.basisTarget t j ≠ 1 := by
  classical
  intro equal
  have based : mark.basedTarget t j = 1 := by
    rw [← mark.basisTarget_reads t, equal, map_one]
  have value := congrArg Subtype.val based
  rw [mark.basedTarget_val] at value
  let f := MulAut.conj (gauge t FreeGroup.of (mark.vertex j))
  have maps : f (FreeGroup.mk (mark.word j)) = f 1 := by
    rw [map_one]
    exact value
  have empty := congrArg FreeGroup.toWord (f.injective maps)
  rw [FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp reduced.isReduced] at empty
  exact nonempty empty

/-- Reverting from the free basis to the physical based loops is a
degree-one relative map on the same marked boundary components. -/
noncomputable def basisToLoops : Hom (mark.basedTarget t) (mark.basisTarget t) :=
  Hom.signedLabels _ _ (G.loopBasis t rfl).toMonoidHom (G.loopBasis t rfl).injective
    (fun _ => true) (fun _ => 1) (fun j => by
      simpa only [MulEquiv.coe_toMonoidHom,signed,ite_true,one_mul,inv_one,mul_one] using
        mark.basisTarget_reads t j)

variable [Fintype J]

noncomputable def restoreBasedFamily (S : FreePairFamily (mark.basisTarget t)) :
    FreePairFamily (mark.basedTarget t) :=
  S.post (mark.basisToLoops t) 1 Nat.one_pos id_degree

theorem restoreBasedFamily_sheets (S : FreePairFamily (mark.basisTarget t)) :
    (mark.restoreBasedFamily t S).sheets = S.sheets :=
  one_mul _

theorem restoreBasedFamily_defect (S : FreePairFamily (mark.basisTarget t)) :
    (mark.restoreBasedFamily t S).defect = S.defect :=
  rfl

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E : Type} {w : Multiword I E}
variable (positive : ∀ i, 0 < (w i).length)

/-- Realize a replacement in the free basis of a marked component.
The graph and peripheral cover use the physical circuit words. -/
theorem firstPhase_familyCover [Finite I] (G : PeripheralGraph w) (t : Choice G.src G.dst)
    (S : FreePairFamily ((G.firstPhaseMarking positive).basisTarget t))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)) :
    ∃ H : PeripheralGraph w, ∃ C : VisitCover H G S.sheets,
      H.eulerDefect = S.defect ∧ H.EdgesRead ∧ Nonempty C.Immersion := by
  classical
  let mark := G.firstPhaseMarking positive
  let _ := Fintype.ofFinite (G.FirstCircuits positive)
  obtain ⟨H,C,defect,read,immersed⟩ := mark.relativeFamilyCover t (mark.restoreBasedFamily t S)
    (mark.word_cyclicallyReduced (G.noBacktracking_of_reduced reduced))
    (G.firstPhaseMarking_nonempty positive)
  rw [mark.restoreBasedFamily_defect] at defect
  revert C immersed
  rw [mark.restoreBasedFamily_sheets]
  exact fun C immersed => ⟨H,C,defect,read,immersed⟩

variable [Fintype I] (G : PeripheralGraph w) (read : G.EdgesRead)

local notation "H" => G.splitWhitehead read

/-- Use the free coordinates of an actual component of the separated
Whitehead graph in the strict comparison after attaching the copies. -/
theorem replaceCanonicalWhiteheadComponent (visited : ∀ v : G.V, ∃ s, G.vertex s = v)
    (c : Cluster (H).src (H).dst)
    (S : FreePairFamily ((((H).connectedPart c).firstPhaseMarking positive).basisTarget ((H).componentTree c)))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (better : (S.sheets : ℤ) * ((H).connectedPart c).eulerDefect < S.defect) :
    ∃ W : PeripheralGraph w, ∃ C : VisitCover W G S.sheets,
      Nonempty C.Immersion ∧ (S.sheets : ℤ) * G.eulerDefect < W.eulerDefect := by
  classical
  let A := (H).connectedPart c
  let mark := A.firstPhaseMarking positive
  let t := (H).componentTree c
  let _ := Fintype.ofFinite (A.FirstCircuits positive)
  have improvement : ((mark.restoreBasedFamily t S).sheets : ℤ) *
      ((Nat.card (NonTree t) : ℤ) - 1) < (mark.restoreBasedFamily t S).defect := by
    rw [mark.restoreBasedFamily_sheets,mark.restoreBasedFamily_defect,← A.eulerDefect_eq_basis_rank t]
    exact better
  obtain ⟨W,C,immersed,strict⟩ := G.replaceWhiteheadComponent read visited c mark t
    (mark.restoreBasedFamily t S) (mark.word_cyclicallyReduced (A.noBacktracking_of_reduced reduced))
    (A.firstPhaseMarking_nonempty positive) improvement
  rw [mark.restoreBasedFamily_sheets] at strict
  revert C immersed
  rw [mark.restoreBasedFamily_sheets]
  exact fun C immersed => ⟨W,C,immersed,strict⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.basisTarget_nontrivial
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.basisToLoops
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.firstPhase_familyCover
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.replaceCanonicalWhiteheadComponent
