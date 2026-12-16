import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedGauges

/-! Folding the two copies induces an isomorphism of the based loop
groups. Walk lifting proves surjectivity, and gauge descent supplies
a left inverse on each based loop. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

variable {I E : Type} {w : Multiword I E}

abbrev loopGroup (G : PeripheralGraph w) (v : G.V) : Subgroup (FreeGroup G.E') :=
  loops G.src G.dst id v

namespace Projection

variable {G H K : PeripheralGraph w}

def edgeHom (P : Projection H G) : FreeGroup H.E' →* FreeGroup G.E' :=
  FreeGroup.lift (FreeGroup.of ∘ P.edgeMap)

theorem edge_value (P : Projection H G) (p : Word H.E') :
    P.edgeHom (value FreeGroup.of p) = value (FreeGroup.of ∘ P.edgeMap) p := by
  rw [← val_map]
  apply congrArg (fun f => value f p)
  funext e
  exact FreeGroup.lift_apply_of

/-- The actual map on based loop groups induced by projection of edges. -/
def loopMap (P : Projection H G) (u : H.V) : H.loopGroup u →* G.loopGroup (P.vertexMap u) where
  toFun y := ⟨P.edgeHom y.val, by
    obtain ⟨p,walk,eq⟩ := y.property
    refine ⟨p.map P.dartMap,P.map_trace walk,?_⟩
    change value FreeGroup.of (p.map P.dartMap) = P.edgeHom y.val
    rw [P.map_value, ← eq]
    exact (P.edge_value p).symm⟩
  map_one' := Subtype.ext P.edgeHom.map_one
  map_mul' y z := Subtype.ext (P.edgeHom.map_mul y.val z.val)

theorem loopMap_id (u : G.V) :
    (Projection.id G).loopMap u = MonoidHom.id (G.loopGroup u) := by
  have eq : (Projection.id G).edgeHom = MonoidHom.id (FreeGroup G.E') := by
    apply FreeGroup.ext_hom
    intro e
    exact FreeGroup.lift_apply_of
  apply MonoidHom.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun eq z.val)

theorem loopMap_trans (Q : Projection K H) (P : Projection H G) (u : K.V) :
    (Q.trans P).loopMap u = (P.loopMap (Q.vertexMap u)).comp (Q.loopMap u) := by
  have eq : (Q.trans P).edgeHom = P.edgeHom.comp Q.edgeHom := by
    apply FreeGroup.ext_hom
    intro e
    simp only [edgeHom,MonoidHom.comp_apply,FreeGroup.lift_apply_of,Function.comp_apply]
    rfl
  apply MonoidHom.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun eq z.val)

/-- Every old basepoint has a lift at which the indicated map of
based loop groups is an isomorphism. -/
def PreservesLoops (P : Projection H G) : Prop :=
  ∀ u : G.V, ∃ v : H.V, P.vertexMap v = u ∧ Function.Bijective (P.loopMap v)

theorem preserves_id (G : PeripheralGraph w) : (Projection.id G).PreservesLoops := by
  intro u
  refine ⟨u,rfl,?_⟩
  rw [loopMap_id]
  exact Function.bijective_id

theorem preserves_trans (Q : Projection K H) (P : Projection H G)
    (q : Q.PreservesLoops) (p : P.PreservesLoops) : (Q.trans P).PreservesLoops := by
  intro u
  obtain ⟨v,vu,bv⟩ := p u
  obtain ⟨x,xv,bx⟩ := q v
  have mapped : Function.Bijective (P.loopMap (Q.vertexMap x)) := by
    rw [xv]
    exact bv
  refine ⟨x,(congrArg P.vertexMap xv).trans vu,?_⟩
  rw [loopMap_trans]
  exact mapped.comp bx

end Projection

namespace TurnPartition

variable {G : PeripheralGraph w} {a : Lit G.E'} (C : TurnPartition G a)

private theorem foldLoops_left (x : G.V) (y : C.graph.loopGroup (some x)) :
    FreeGroup.lift (C.descendLabels FreeGroup.of) (C.projection.edgeHom y.val) = y.val := by
  obtain ⟨p,walk,eq⟩ := y.property
  change Word (Option G.E') at p
  change Trace C.source C.target (some x) p (some x) at walk
  let element : FreeGroup (Option G.E') := y.val
  have readsElement : value FreeGroup.of p = element := eq
  let back := FreeGroup.lift (C.descendLabels FreeGroup.of)
  change back (C.projection.edgeHom element) = element
  let forward : Option G.E' → FreeGroup G.E' := FreeGroup.of ∘ forgetEdge a
  have reading : C.projection.edgeHom (value FreeGroup.of p) = value forward p :=
    C.projection.edge_value p
  have labels : back ∘ forward = C.descendLabels FreeGroup.of ∘ forgetEdge a := by
    funext e
    exact FreeGroup.lift_apply_of
  calc
    back (C.projection.edgeHom element) = back (value forward p) :=
      congrArg back ((congrArg C.projection.edgeHom readsElement.symm).trans reading)
    _ = value (back ∘ forward) p := (val_map back forward p).symm
    _ = value (C.descendLabels FreeGroup.of ∘ forgetEdge a) p :=
      congrArg (fun f => value f p) labels
    _ = splitGauge a FreeGroup.of (some x) * value FreeGroup.of p *
          (splitGauge a FreeGroup.of (some x))⁻¹ := C.descended_value FreeGroup.of walk
    _ = value FreeGroup.of p := by simp only [splitGauge,one_mul,inv_one,mul_one]
    _ = element := readsElement

theorem foldLoops_bijective (x : G.V) : Function.Bijective (C.projection.loopMap (some x)) := by
  constructor
  · intro y z eq
    have same := congrArg (fun e : G.loopGroup x => FreeGroup.lift (C.descendLabels FreeGroup.of) e.val) eq
    exact Subtype.ext ((C.foldLoops_left x y).symm.trans (same.trans (C.foldLoops_left x z)))
  · intro z
    obtain ⟨p,walk,eq⟩ := z.property
    obtain ⟨q,up,read⟩ := C.lift_trace FreeGroup.of walk (u := some x) (v := some x) rfl rfl
    let y : C.graph.loopGroup (some x) := ⟨value FreeGroup.of q,⟨q,up,rfl⟩⟩
    exact ⟨y,Subtype.ext ((C.projection.edge_value q).trans (read.trans eq))⟩

/-- A homotopy-equivalent edge fold, on the based free groups of the
two graphs. The map is induced by the actual projection of edges. -/
noncomputable def loopEquiv (x : G.V) : C.graph.loopGroup (some x) ≃* G.loopGroup x :=
  MulEquiv.ofBijective (C.projection.loopMap (some x)) (C.foldLoops_bijective x)

theorem loopEquiv_val (x : G.V) (y : C.graph.loopGroup (some x)) :
    (C.loopEquiv x y).val = C.projection.edgeHom y.val := rfl

theorem projection_preserves (C : TurnPartition G a) : C.projection.PreservesLoops :=
  fun x => ⟨some x,rfl,C.foldLoops_bijective x⟩

end TurnPartition
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.preserves_trans
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.loopEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.projection_preserves
