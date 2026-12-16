import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedMarkings

/-! A path changes the basepoint of the physical loop group.
Projection commutes with this conjugation. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}

/-- A path from `u` to `v` bases a loop at `v` by going from `u`
along the path and back. -/
def changeLoopBase {u v : H.V} {g : FreeGroup H.E'}
    (path : g ∈ PathValues H.src H.dst _root_.id u v) :
    H.loopGroup v ≃* H.loopGroup u where
  toFun x := ⟨g * x.val * g⁻¹,
    product_paths H.src H.dst id (product_paths H.src H.dst id path x.property)
      (invert_path H.src H.dst id path)⟩
  invFun x := ⟨g⁻¹ * x.val * g,
    product_paths H.src H.dst id (product_paths H.src H.dst id (invert_path H.src H.dst id path)
      x.property) path⟩
  left_inv x := by
    apply Subtype.ext
    change g⁻¹ * (g * x.val * g⁻¹) * g = x.val
    group
  right_inv x := by
    apply Subtype.ext
    change g * (g⁻¹ * x.val * g) * g⁻¹ = x.val
    group
  map_mul' x y := by
    apply Subtype.ext
    change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
    group

namespace Projection

variable (P : Projection H G)

theorem map_edge_path {u v : H.V} {g : FreeGroup H.E'}
    (path : g ∈ PathValues H.src H.dst _root_.id u v) :
    P.edgeHom g ∈ PathValues G.src G.dst _root_.id (P.vertexMap u) (P.vertexMap v) := by
  obtain ⟨p,walk,reads⟩ := path
  change value FreeGroup.of p = g at reads
  exact ⟨p.map P.dartMap,P.map_trace walk,
    (P.map_value FreeGroup.of p).trans ((P.edge_value p).symm.trans (congrArg P.edgeHom reads))⟩

theorem loopMap_changeBase {u v : H.V} {g : FreeGroup H.E'}
    (path : g ∈ PathValues H.src H.dst _root_.id u v) (x : H.loopGroup v) :
    P.loopMap u (changeLoopBase path x) = changeLoopBase (P.map_edge_path path) (P.loopMap v x) := by
  apply Subtype.ext
  change P.edgeHom (g * x.val * g⁻¹) = P.edgeHom g * P.edgeHom x.val * (P.edgeHom g)⁻¹
  simp only [map_mul,map_inv]

/-- Bijectivity on one based loop group extends along any path. -/
theorem loopMap_bijective_of_reachable {u v : H.V} (walk : (links H.src H.dst).Reachable u v)
    (bijective : Bijective (P.loopMap u)) : Bijective (P.loopMap v) := by
  obtain ⟨p,trace⟩ := trace_of_reachable H.src H.dst walk
  have path : value FreeGroup.of p ∈ PathValues H.src H.dst _root_.id u v := ⟨p,trace,rfl⟩
  let ahead := changeLoopBase path
  let back := changeLoopBase (P.map_edge_path path)
  have equal : (⇑(P.loopMap v)) = back.symm ∘ P.loopMap u ∘ ahead := by
    funext x
    change P.loopMap v x = back.symm (P.loopMap u (ahead x))
    exact ((congrArg back.symm (P.loopMap_changeBase path x)).trans (back.symm_apply_apply _)).symm
  rw [equal]
  exact back.symm.bijective.comp (bijective.comp ahead.bijective)

end Projection

namespace TurnPartition

variable {a : Lit G.E'} (C : TurnPartition G a)

/-- Both basepoints over the split vertex induce the same bijectivity
on physical loop groups. -/
theorem loopMap_bijective (u : C.graph.V) : Bijective (C.projection.loopMap u) := by
  change Option G.V at u
  cases u with
  | some x => exact C.foldLoops_bijective x
  | none =>
    have reachable : (links C.graph.src C.graph.dst).Reachable (some (G.splitSite a)) none :=
      C.lift_reachable _ _ SimpleGraph.Reachable.rfl
    exact C.projection.loopMap_bijective_of_reachable reachable (C.foldLoops_bijective (G.splitSite a))

end TurnPartition

namespace Unfolding

/-- A finite unfolding preserves the actual based loop groups at
every vertex of the unfolded graph. -/
theorem loopMap_bijective {P : Projection H G} (chain : Unfolding P) :
    ∀ u : H.V, Bijective (P.loopMap u) := by
  induction chain with
  | refl =>
    intro u
    rw [Projection.loopMap_id]
    exact bijective_id
  | step C _ ih =>
    intro u
    rw [Projection.loopMap_trans]
    exact (C.loopMap_bijective _).comp (ih u)

end Unfolding
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.loopMap_bijective_of_reachable
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.loopMap_bijective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Unfolding.loopMap_bijective
