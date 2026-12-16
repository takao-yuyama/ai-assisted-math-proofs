import WellNestedWordProblem.RelativeSurfaceMaps.CircuitEnumeration
import WellNestedWordProblem.RelativeSurfaceMaps.LoopBasis
import WellNestedWordProblem.RelativeSurfaceMaps.FreePairFamily
import WellNestedWordProblem.RelativeSurfaceMaps.SignedPeripheralMaps

/-! Regard a family mapping into the based loops of the original
graph as a family in the free group on its actual edges. Moving the
peripheral conjugators along the original stems makes the prescribed
words be the literal circuit words. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J) (t : Choice G.src G.dst)

/-- A peripheral circuit expressed in the based loop group of the
original graph. -/
noncomputable def basedTarget (j : J) : G.loopGroup t.tree.root :=
  G.loopBasis t rfl (eval (contract t (mark.word j)))

theorem basedTarget_val (j : J) :
    (mark.basedTarget t j).val =
      gauge t FreeGroup.of (mark.vertex j) * FreeGroup.mk (mark.word j) *
        (gauge t FreeGroup.of (mark.vertex j))⁻¹ := by
  simpa only [basedTarget,WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,mk_eval] using
    G.loopBasis_trace t rfl (mark.trace j)

/-- The inclusion into the free group on physical edges, recording
the basepoint stem of each peripheral circuit. -/
noncomputable def toEdgeWords :
    Hom (fun j => FreeGroup.mk (mark.word j)) (mark.basedTarget t) :=
  Hom.signedLabels (mark.basedTarget t) (fun j => FreeGroup.mk (mark.word j))
    (G.loopGroup t.tree.root).subtype Subtype.val_injective (fun _ => true)
    (fun j => gauge t FreeGroup.of (mark.vertex j))
    (fun j => by simpa only [Subgroup.subtype_apply,signed,ite_true] using mark.basedTarget_val t j)

variable [Fintype J] (S : FreePairFamily (mark.basedTarget t))

/-- The same source family, now marked by the literal peripheral
edge words in the original graph. -/
noncomputable def edgeFamily : FreePairFamily (fun j => FreeGroup.mk (mark.word j)) :=
  S.post (mark.toEdgeWords t) 1 (by decide) id_degree

theorem edgeFamily_sheets : (mark.edgeFamily t S).sheets = S.sheets := one_mul _

theorem edgeFamily_defect : (mark.edgeFamily t S).defect = S.defect := rfl

theorem edgeFamily_range (p : S.Parts) :
    ((mark.edgeFamily t S).map p).hom.range ≤ G.loopGroup t.tree.root := by
  rintro _ ⟨x,rfl⟩
  exact ((S.map p).hom x).property

theorem edgeFamily_turn_path (p : S.Parts) (j : S.Boundary p) :
    ((mark.edgeFamily t S).map p).turn j ∈
      PathValues G.src G.dst id t.tree.root (mark.vertex (((mark.edgeFamily t S).map p).port j)) :=
  product_paths G.src G.dst id ((S.map p).turn j).property (gauge_path G.src G.dst id t _)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.toEdgeWords
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.edgeFamily_turn_path
