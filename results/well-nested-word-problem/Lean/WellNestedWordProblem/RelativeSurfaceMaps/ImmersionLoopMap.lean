import WellNestedWordProblem.RelativeSurfaceMaps.VisitImmersion
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedLoopGroups

/-! The immersion obtained after attaching the replacement is
injective on based loop groups, even if the whole graph is disconnected. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

private theorem track_trace {V A B : Type} [Finite V] {src dst : A → V} {label : A → B}
    (folded : Folded src dst label) {u v : V} {w : Word A} (path : Trace src dst u w v)
    (z : FreeGroup A) :
    track folded FreeGroup.of (value (spelling (l := label)) w) (v,z) =
      (u,value FreeGroup.of w * z) := by
  induction path with
  | nil b => simp
  | cons a p b tail ih =>
    rw [val_cons,val_cons,map_mul,Equiv.Perm.mul_apply,ih]
    rcases a with ⟨e,bit⟩
    cases bit
    · change track folded FreeGroup.of (spelling (l := label) e)⁻¹
        (src e,value FreeGroup.of p * z) = (dst e,(FreeGroup.of e)⁻¹ * value FreeGroup.of p * z)
      rw [uncross_edge,mul_assoc]
    · change track folded FreeGroup.of (spelling (l := label) e)
        (dst e,value FreeGroup.of p * z) = (src e,FreeGroup.of e * value FreeGroup.of p * z)
      rw [cross_edge,mul_assoc]

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}

/-- A locally injective edge labelling is injective on based loop words. -/
theorem folded_map_injective {B : Type} {label : H.E' → B} (folded : Folded H.src H.dst label)
    (v : H.V) : Function.Injective (fun g : H.loopGroup v => FreeGroup.map label g.val) := by
  let m := FreeGroup.map label
  let recover (g : FreeGroup B) := track folded FreeGroup.of g (v,1)
  have reads (g : H.loopGroup v) : recover (m g.val) = (v,g.val) := by
    obtain ⟨p,path,read⟩ := g.property
    change value FreeGroup.of p = g.val at read
    have step := track_trace folded path 1
    have letters : spelling (l := label) = m ∘ FreeGroup.of := by
      funext e
      exact FreeGroup.map.of.symm
    rw [letters,val_map,read,mul_one] at step
    exact step
  intro a b eq
  apply Subtype.ext
  exact congrArg Prod.snd ((reads a).symm.trans ((congrArg recover eq).trans (reads b)))

/-- A projection that is locally injective on darts is injective
on based loop groups. -/
theorem Projection.loopMap_injective_of_folded (P : Projection H G)
    (folded : Folded H.src H.dst P.edgeMap) (v : H.V) :
    Function.Injective (P.loopMap v) := by
  have homEq : P.edgeHom = FreeGroup.map P.edgeMap := by
    apply FreeGroup.ext_hom
    intro e
    rw [FreeGroup.map.of]
    exact FreeGroup.lift_apply_of
  intro a b same
  apply folded_map_injective folded v
  have read : P.edgeHom a.val = P.edgeHom b.val := congrArg Subtype.val same
  simpa only [homEq] using read

namespace VisitCover.Immersion

variable {d : ℕ} {C : VisitCover H G d} (D : C.Immersion)

/-- The map on free words induced by the edge map is injective on
the based loop subgroup at every vertex. -/
theorem basedEdgeMap_injective (v : H.V) :
    Function.Injective (fun g : H.loopGroup v => FreeGroup.map D.edgeMap g.val) :=
  folded_map_injective D.folded v

end VisitCover.Immersion

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.loopMap_injective_of_folded
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.Immersion.basedEdgeMap_injective
