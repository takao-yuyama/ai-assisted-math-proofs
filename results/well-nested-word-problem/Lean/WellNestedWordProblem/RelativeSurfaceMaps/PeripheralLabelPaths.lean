import WellNestedWordProblem.RelativeSurfaceMaps.ImmersionLoopMap
import WellNestedWordProblem.RelativeSurfaceMaps.GraphSheets

/-! Labelled path values in a folded graph and transport through a
projection of peripheral graphs. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

private theorem track_trace {V A B R : Type} [Finite V] [Group R]
    {src dst : A → V} {label : A → B} (folded : Folded src dst label)
    (letters : A → R) {u v : V} {p : Word A} (walk : Trace src dst u p v) (z : R) :
    track folded letters (value (spelling (l := label)) p) (v,z) =
      (u,value letters p * z) := by
  induction walk with
  | nil b => simp
  | cons a q b tail ih =>
    rw [val_cons,val_cons,map_mul,Equiv.Perm.mul_apply,ih]
    rcases a with ⟨e,bit⟩
    cases bit
    · change track folded letters (spelling (l := label) e)⁻¹
        (src e,value letters q * z) = (dst e,(letters e)⁻¹ * value letters q * z)
      rw [uncross_edge,mul_assoc]
    · change track folded letters (spelling (l := label) e)
        (dst e,value letters q * z) = (src e,letters e * value letters q * z)
      rw [cross_edge,mul_assoc]

/-- A group element read along a physical path in a folded graph has
at most one endpoint from a prescribed initial vertex. -/
theorem endpoint_eq_of_value {V A B : Type} [Finite V] {src dst : A → V} {label : A → B}
    (folded : Folded src dst label) {u v v' : V} {g : FreeGroup B}
    (first : g ∈ PathValues src dst label u v) (second : g ∈ PathValues src dst label u v') :
    v = v' := by
  obtain ⟨p,walk,read⟩ := first
  obtain ⟨q,walk',read'⟩ := second
  have a := track_trace folded FreeGroup.of walk (value FreeGroup.of p)⁻¹
  have b := track_trace folded FreeGroup.of walk' (value FreeGroup.of q)⁻¹
  rw [read,mul_inv_cancel] at a
  rw [read',mul_inv_cancel] at b
  exact congrArg Prod.fst ((track folded FreeGroup.of g).injective (a.trans b.symm))

end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

def readLabel (G : PeripheralGraph w) (p : Word G.E') : FreeGroup E :=
  value (spelling (l := G.label)) p

theorem readLabel_eq_mk (G : PeripheralGraph w) (p : Word G.E') :
    G.readLabel p = FreeGroup.mk (rename G.label p) := by
  symm
  rw [mk_eval,← WellNestedWordProblem.BassSerre.CyclicVertex.value_eq]
  exact rename_value ..

theorem map_readLabel (G : PeripheralGraph w) (p : Word G.E') :
    FreeGroup.map G.label (value FreeGroup.of p) = G.readLabel p := by
  rw [← val_map]
  apply congrArg (fun f => value f p)
  funext e
  exact FreeGroup.map.of

/-- Read the labels of an element of the physical based loop group. -/
def labelLoop (G : PeripheralGraph w) (u : G.V) : G.loopGroup u →* FreeGroup E :=
  (FreeGroup.map G.label).comp (G.loopGroup u).subtype

theorem labelLoop_path (G : PeripheralGraph w) (u : G.V) (x : G.loopGroup u) :
    G.labelLoop u x ∈ PathValues G.src G.dst G.label u u := by
  obtain ⟨p,walk,read⟩ := x.property
  change value FreeGroup.of p = x.val at read
  exact ⟨p,walk,(G.map_readLabel p).symm.trans (congrArg (FreeGroup.map G.label) read)⟩

namespace Projection

variable {H G : PeripheralGraph w} (P : Projection H G)

theorem readLabel_map (p : Word H.E') :
    G.readLabel (p.map P.dartMap) = H.readLabel p := by
  unfold readLabel
  refine (P.map_value (spelling (l := G.label)) p).trans ?_
  apply congrArg (fun f => value f p)
  funext e
  exact congrArg FreeGroup.of (P.label e)

theorem map_labelPath {u v : H.V} {g : FreeGroup E}
    (path : g ∈ PathValues H.src H.dst H.label u v) :
    g ∈ PathValues G.src G.dst G.label (P.vertexMap u) (P.vertexMap v) := by
  obtain ⟨p,walk,read⟩ := path
  exact ⟨p.map P.dartMap,P.map_trace walk,(P.readLabel_map p).trans read⟩

theorem labelLoop_map (u : H.V) (x : H.loopGroup u) :
    G.labelLoop (P.vertexMap u) (P.loopMap u x) = H.labelLoop u x := by
  have names : (FreeGroup.map G.label).comp P.edgeHom = FreeGroup.map H.label := by
    apply FreeGroup.ext_hom
    intro e
    change FreeGroup.map G.label (FreeGroup.lift (FreeGroup.of ∘ P.edgeMap) (FreeGroup.of e)) =
      FreeGroup.map H.label (FreeGroup.of e)
    simp only [FreeGroup.lift_apply_of,Function.comp_apply,FreeGroup.map.of]
    exact congrArg FreeGroup.of (P.label e)
  exact DFunLike.congr_fun names x.val

theorem labelLoop_injective (folded : Folded G.src G.dst G.label)
    (u : H.V) (injective : Function.Injective (P.loopMap u)) :
    Function.Injective (H.labelLoop u) := by
  intro a b same
  apply injective
  apply folded_map_injective (H := G) folded (P.vertexMap u)
  exact (P.labelLoop_map u a).trans (same.trans (P.labelLoop_map u b).symm)

end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.endpoint_eq_of_value
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.map_labelPath
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.labelLoop_injective
