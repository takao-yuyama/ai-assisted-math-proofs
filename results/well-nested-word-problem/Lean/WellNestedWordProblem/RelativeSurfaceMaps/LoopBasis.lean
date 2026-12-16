import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedLoopGroups
import WNBassMarkedPorts

/-! A spanning tree gives coordinates for the actual based loop group
on physical edges. A peripheral circuit is based by the tree path. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

noncomputable def loopBasis (t : Choice G.src G.dst) {b : G.V} (root : t.tree.root = b) :
    FreeGroup (NonTree t) ≃* G.loopGroup b := by
  let φ := embedding (l := id) t
  have injective : Function.Injective φ :=
    folded_injective ⟨fun _ _ eq _ => eq, fun _ _ eq _ => eq⟩ t
  have range : φ.range = G.loopGroup b :=
    (loop_group G.src G.dst id t).trans (congrArg G.loopGroup root)
  exact (MonoidHom.ofInjective (f := φ) injective).trans (MulEquiv.subgroupCongr range)

theorem loopBasis_val (t : Choice G.src G.dst) {b : G.V} (root : t.tree.root = b)
    (x : FreeGroup (NonTree t)) : (G.loopBasis t root x).val = embedding (l := id) t x := rfl

theorem loopBasis_trace (t : Choice G.src G.dst) {b v : G.V} (root : t.tree.root = b)
    {p : Word G.E'} (walk : Trace G.src G.dst v p v) :
    (G.loopBasis t root (eval (contract t p))).val =
      gauge t FreeGroup.of v * value FreeGroup.of p * (gauge t FreeGroup.of v)⁻¹ := by
  rw [G.loopBasis_val, ← WellNestedWordProblem.BassSerre.CyclicVertex.value_eq, ← val_map, ← trace_eval G.src G.dst t _ walk]
  apply congrArg (fun f => value f (contract t p))
  funext e
  exact FreeGroup.lift_apply_of

theorem tree_stem (t : Choice G.src G.dst) {b v : G.V} (root : t.tree.root = b) :
    ∃ q : Word G.E', Trace G.src G.dst b q v ∧ value FreeGroup.of q = gauge t FreeGroup.of v := by
  obtain ⟨q,path,eq⟩ := gauge_path G.src G.dst id t v
  exact ⟨q,root ▸ path,eq⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.loopBasis_trace
