import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalEdgeFamily
import WellNestedWordProblem.RelativeSurfaceMaps.CorePhaseSheets
import WellNestedWordProblem.RelativeSurfaceMaps.RephaseCover
import WellNestedWordProblem.RelativeSurfaceMaps.VisitImmersion
import WellNestedWordProblem.RelativeSurfaceMaps.CoreWhiteheadFamily
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldCut

/-! A family of essential maps into the based loop group of a
component gives a replacement over that component's actual graph.
The relative cosets locate its vertices and the same physical edge
names give the edge map. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning

/-- With the basis given by the non-tree edges, the rank contribution
in the rigid-vertex comparison is the actual graph's Euler defect. -/
theorem eulerDefect_eq_basis_rank {I E : Type} {w : Multiword I E}
    (G : PeripheralGraph w) (t : Choice G.src G.dst) :
    G.eulerDefect = (Nat.card (NonTree t) : ℤ) - 1 := by
  let _ : Fintype G.V := Fintype.ofFinite _
  let _ : Fintype G.E' := Fintype.ofFinite _
  have count := euler t
  rw [← Nat.card_eq_fintype_card (α := G.V), ← Nat.card_eq_fintype_card (α := G.E')] at count
  change Nat.card (NonTree t) + Nat.card G.V = Nat.card G.E' + 1 at count
  change (Nat.card G.E' : ℤ) - Nat.card G.V = _
  omega

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J) (t : Choice G.src G.dst)

/-- Realize the replacement family by finite graphs over the original
component, with its uniform peripheral degree and Euler defect.
Every new edge is read and the edge map is an immersion over the
physical edges of the original component. -/
theorem relativeFamilyCover [Fintype J] [DecidableEq G.E']
    (S : FreePairFamily (mark.basedTarget t))
    (reduced : ∀ j, FreeGroup.IsCyclicallyReduced (mark.word j))
    (nonempty : ∀ j, mark.word j ≠ []) :
    ∃ H : PeripheralGraph w, ∃ C : VisitCover H G S.sheets,
      H.eulerDefect = S.defect ∧ H.EdgesRead ∧ Nonempty C.Immersion := by
  have live (j : J) : ¬IsOfFinOrder (FreeGroup.mk (mark.word j)) := by
    intro finite
    apply nonempty j
    have eq := congrArg FreeGroup.toWord ((isOfFinOrder_iff_eq_one _).mp finite)
    rw [FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp (reduced j).isReduced] at eq
    exact eq
  let F := mark.edgeFamily t S
  have reads : ∀ j, FreeGroup.mk (mark.word j) = FreeGroup.mk (mark.word j) := fun _ => rfl
  obtain ⟨M,loops,leafless,χ⟩ := F.prescribed_cores mark.word reads reduced nonempty
  let T (p : F.Parts) := PhaseTracks.ofLoops (F.map p) mark.word (M p) (loops p)
  let K := markedGraph T reads live
  let sheet (v : K.V) := coarsen (mark.edgeFamily_range t S v.1) ((M v.1).site v.2)
  have visited (s : K.Visit) :
      sheet (K.vertex s) = G.vertexSheet t (G.vertex (mark.tagVisit (K.phase s))) := by
    exact (congrArg sheet (marked_vertex T reads live s)).trans
      (PhaseTracks.coarsen_visit mark t (T s.1) (mark.edgeFamily_range t S s.1)
        (mark.edgeFamily_turn_path t S s.1) s.2)
  have located (v : K.V) : ∃ u : G.V, G.vertexSheet t u = sheet v := by
    obtain ⟨a,used⟩ := marked_nonempty T reads live leafless v
    obtain ⟨s,at_,_⟩ := K.mem_used.mp used
    exact ⟨G.vertex (mark.tagVisit (K.phase s)),
      (visited s).symm.trans (congrArg sheet at_)⟩
  let loc (v : K.V) : G.V := (located v).choose
  have site (s : K.Visit) : loc (K.vertex s) = G.vertex (mark.tagVisit (K.phase s)) :=
    G.vertexSheet_injective t
      (((located (K.vertex s)).choose_spec).trans (visited s))
  let H := mark.rephase K loc site
  have count (a : Tag mark.word) :
      Nat.card {v : K.V // a ∈ K.used v} = S.sheets :=
    (marked_count T reads live a).trans (mark.edgeFamily_sheets t S)
  let C : VisitCover H G S.sheets := mark.rephaseCover K loc site S.sheets count
  have read : H.EdgesRead := marked_traversed T reads live leafless
  have defect : H.eulerDefect = S.defect :=
    (mark.rephase_defect K loc site).trans ((marked_defect T reads live χ).trans (mark.edgeFamily_defect t S))
  refine ⟨H,C,defect,read,⟨K.label,?_,?_,fun _ => rfl,?_,marked_folded T reads live⟩⟩
  · intro e
    exact mark.rephase_edge_end K loc site ⟨e,read e⟩ true
  · intro e
    exact mark.rephase_edge_end K loc site ⟨e,read e⟩ false
  · intro s
    exact (K.dart_label s).trans (mark.tagVisit_dart (K.phase s)).symm

variable {G₂ Q : PeripheralGraph w} {X : Type}

/-- Glue the actual replacement family into an exact wedge. The result
has strictly larger Euler defect per peripheral sheet and immerses
into the original wedge over its physical edges. -/
theorem replaceByFamily [Fintype J] [DecidableEq G.E']
    (S : FreePairFamily (mark.basedTarget t))
    (reduced : ∀ j, FreeGroup.IsCyclicallyReduced (mark.word j))
    (nonempty : ∀ j, mark.word j ≠ [])
    (F : AttachmentForest X (G.disjointSum G₂).V)
    (P : Projection (G.disjointSum G₂) Q)
    (vertices : Function.Surjective P.vertexMap)
    (fibres : ∀ u v, P.vertexMap u = P.vertexMap v ↔ F.terminal u = F.terminal v)
    (edges : Function.Bijective P.edgeMap)
    (visited : ∀ v : (G.disjointSum G₂).V,
      ∃ s : (G.disjointSum G₂).Visit, (G.disjointSum G₂).vertex s = v)
    (improvement : (S.sheets : ℤ) * ((Nat.card (NonTree t) : ℤ) - 1) < S.defect) :
    ∃ W : PeripheralGraph w, ∃ C : VisitCover W Q S.sheets,
      Nonempty C.Immersion ∧ (S.sheets : ℤ) * Q.eulerDefect < W.eulerDefect := by
  obtain ⟨H,C,χ,_,⟨D⟩⟩ := mark.relativeFamilyCover t S reduced nonempty
  let cover := C.disjointSum (copiesCover G₂ S.sheets)
  let immersion := D.disjointSum (VisitCover.Immersion.copies G₂ S.sheets)
  let lift := cover.liftVisitedAttachments F visited
  have located : lift.vertexMap = cover.vertexMap := rfl
  have joins (e : X) : P.vertexMap (F.child e) = P.vertexMap (F.parent e) :=
    (fibres _ _).mpr (F.terminal_child e)
  have base := F.originalWedge_defect P vertices fibres edges
  have better : (S.sheets : ℤ) * (G.disjointSum G₂).eulerDefect <
      (H.disjointSum (G₂.copies S.sheets)).eulerDefect := by
    rw [disjointSum_defect,disjointSum_defect,copies_defect,χ,mul_add,G.eulerDefect_eq_basis_rank t]
    omega
  exact ⟨_,lift.liftedWedgeCover cover P located joins,
    ⟨lift.liftedWedgeImmersion cover P located joins immersion edges.injective⟩,
    lift.liftedWedge_strict cover P located joins base better⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.relativeFamilyCover
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.replaceByFamily
