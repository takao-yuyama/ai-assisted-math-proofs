import WellNestedWordProblem.RelativeSurfaceMaps.FoldImmersion
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedLoopGroups

/-! The rank-preserving fold of a lifted graph also injects its based
loop groups. The inverse on loops is read with vertex gauges. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G U : PeripheralGraph w}

namespace FoldPairs

variable {X : Type} (F : FoldPairs H X)

/-- If the adjusted edge values agree on the matched pairs, the
labels on the quotient recover the old value of a loop up to conjugacy. -/
theorem loopMap_injective_of_gauges (vertexGauge : H.V → FreeGroup H.E')
    (agrees : ∀ x, gauged H.src H.dst vertexGauge FreeGroup.of (F.edges.child x) =
      gauged H.src H.dst vertexGauge FreeGroup.of (F.edges.parent x)) (u : H.V) :
    Function.Injective (F.projection.loopMap u) := by
  let labels := gauged H.src H.dst vertexGauge FreeGroup.of
  let descended (e : F.graph.E') := labels e.val
  let back := FreeGroup.lift descended
  have reads : back.comp F.projection.edgeHom = FreeGroup.lift labels := by
    apply FreeGroup.ext_hom
    intro e
    change back (FreeGroup.lift (FreeGroup.of ∘ F.projection.edgeMap) (FreeGroup.of e)) =
      FreeGroup.lift labels (FreeGroup.of e)
    rw [FreeGroup.lift_apply_of,Function.comp_apply,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    exact F.edges.map_terminal labels agrees e
  have recover (x : H.loopGroup u) :
      back (F.projection.edgeHom x.val) = vertexGauge u * x.val * (vertexGauge u)⁻¹ := by
    obtain ⟨p,walk,spells⟩ := x.property
    change value FreeGroup.of p = x.val at spells
    have r : FreeGroup.lift labels (value FreeGroup.of p) = value labels p := by
      rw [← val_map]
      apply congrArg (fun f => value f p)
      funext e
      exact FreeGroup.lift_apply_of
    calc
      _ = FreeGroup.lift labels x.val := DFunLike.congr_fun reads x.val
      _ = value labels p := (congrArg (FreeGroup.lift labels) spells).symm.trans r
      _ = vertexGauge u * x.val * (vertexGauge u)⁻¹ := by
        rw [← spells]
        exact gauged_value vertexGauge FreeGroup.of walk
  intro x y same
  have eq : back (F.projection.edgeHom x.val) = back (F.projection.edgeHom y.val) :=
    congrArg (fun z : F.graph.loopGroup (F.projection.vertexMap u) => back z.val) same
  rw [recover x,recover y] at eq
  exact Subtype.ext ((MulAut.conj (vertexGauge u)).injective eq)

end FoldPairs

namespace TurnPartition

variable {d : ℕ} {a : Lit G.E'} (B : TurnPartition G a) {C : VisitCover H B.graph d} (D : C.Immersion)

private noncomputable def liftedGauge (v : H.V) : FreeGroup H.E' := open Classical in
  if h : v ∈ Set.range (B.vertexMatching D).child then
    lit FreeGroup.of (h.choose.oldEdge,a.2) * (lit FreeGroup.of (h.choose.newEdge,a.2))⁻¹
  else 1

private theorem liftedGauge_child (p : B.FoldMatch D) :
    B.liftedGauge D ((B.vertexMatching D).child p) =
      lit FreeGroup.of (p.oldEdge,a.2) * (lit FreeGroup.of (p.newEdge,a.2))⁻¹ := by
  have member : (B.vertexMatching D).child p ∈ Set.range (B.vertexMatching D).child := ⟨p,rfl⟩
  rw [liftedGauge,dite_eq_left member]
  rw [(B.vertexMatching D).child_injective member.choose_spec]

private theorem liftedGauge_parent (p : B.FoldMatch D) :
    B.liftedGauge D ((B.vertexMatching D).parent p) = 1 := by
  have absent : (B.vertexMatching D).parent p ∉ Set.range (B.vertexMatching D).child :=
    fun ⟨q,eq⟩ => (B.vertexMatching D).disjoint q p eq
  rw [liftedGauge,dite_eq_right absent]

private theorem liftedGauge_agrees (p : B.FoldMatch D) :
    gauged H.src H.dst (B.liftedGauge D) FreeGroup.of p.newEdge =
      gauged H.src H.dst (B.liftedGauge D) FreeGroup.of p.oldEdge := by
  let labels := gauged H.src H.dst (B.liftedGauge D) FreeGroup.of
  have directed : lit labels (p.newEdge,a.2) = lit labels (p.oldEdge,a.2) := by
    change lit (gauged H.src H.dst (B.liftedGauge D) FreeGroup.of) (p.newEdge,a.2) =
      lit (gauged H.src H.dst (B.liftedGauge D) FreeGroup.of) (p.oldEdge,a.2)
    rw [gauged_lit,gauged_lit]
    have shared : initialEnd H.src H.dst (flip (p.newEdge,a.2)) =
        initialEnd H.src H.dst (flip (p.oldEdge,a.2)) := p.shared
    rw [shared]
    change B.liftedGauge D ((B.vertexMatching D).child p) * _ * _ =
      B.liftedGauge D ((B.vertexMatching D).parent p) * _ * _
    rw [B.liftedGauge_child D p,B.liftedGauge_parent D p]
    group
  exact (signed_twice a.2 (labels p.newEdge)).symm.trans
    ((congrArg (signed a.2) directed).trans (signed_twice a.2 (labels p.oldEdge)))

/-- The simultaneous identifications above one turn partition preserve
injectivity on all based loop groups in the upper graph. -/
theorem liftedFold_loopMap_injective (u : H.V) :
    Function.Injective ((B.liftedFold D).projection.loopMap u) :=
  (B.liftedFold D).loopMap_injective_of_gauges (B.liftedGauge D) (B.liftedGauge_agrees D) u

end TurnPartition

namespace Unfolding

variable {P : Projection U G} (chain : Unfolding P)

include chain in
/-- The lift of a full unfolding has the original Euler defect and
the same visits, and its projection injects all based loop groups. -/
theorem foldImmersion_injective :
    ∀ {H : PeripheralGraph w} {d : ℕ} {C : VisitCover H U d} (D : C.Immersion),
      ∃ F : ImmersionFactorization P D, ∀ u, Function.Injective (F.projection.loopMap u) := by
  induction chain with
  | refl =>
    intro H d C D
    refine ⟨⟨H,Projection.id H,C,D,Function.surjective_id,Function.surjective_id,rfl,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro u
    rw [Projection.loopMap_id]
    exact Function.injective_id
  | step B _ ih =>
    intro H d C D
    obtain ⟨F,injective⟩ := ih D
    let S := B.liftedFold F.immersion
    refine ⟨⟨S.graph,F.projection.trans S.projection,B.foldedCover F.immersion,
      B.foldedImmersion F.immersion,S.vertex_surjective.comp F.vertices,S.edge_surjective.comp F.edges,
      S.graph_defect.trans F.defect,
      fun v => (B.foldedVertex F.immersion (F.projection.vertexMap v)).trans (congrArg B.projection.vertexMap (F.vertex v)),
      fun e => (B.foldedEdge F.immersion (F.projection.edgeMap e)).trans (congrArg B.projection.edgeMap (F.edge e)),
      fun s => (B.foldedVisit F.immersion (F.projection.visitMap s)).trans (congrArg B.projection.visitMap (F.visit s))⟩,?_⟩
    intro u
    rw [Projection.loopMap_trans]
    exact (B.liftedFold_loopMap_injective F.immersion _).comp (injective u)

end Unfolding
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.FoldPairs.loopMap_injective_of_gauges
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.liftedFold_loopMap_injective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Unfolding.foldImmersion_injective
