import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection

/-! Composition and inversion of peripheral graph projections. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G K L : PeripheralGraph w}

theorem equal_of_maps {P Q : Projection H G}
    (vertices : P.vertexMap = Q.vertexMap) (edges : P.edgeMap = Q.edgeMap)
    (visits : P.visitMap = Q.visitMap) : P = Q := by
  cases P
  cases Q
  cases vertices
  cases edges
  cases visits
  rfl

theorem compose_assoc (P : Projection H G) (Q : Projection G K) (R : Projection K L) :
    (P.trans Q).trans R = P.trans (Q.trans R) :=
  equal_of_maps rfl rfl (Equiv.ext fun _ => rfl)

@[simp] theorem id_trans (P : Projection H G) : (id H).trans P = P :=
  equal_of_maps rfl rfl (Equiv.ext fun _ => rfl)

@[simp] theorem trans_id (P : Projection H G) : P.trans (id G) = P :=
  equal_of_maps rfl rfl (Equiv.ext fun _ => rfl)

variable (P : Projection H G)

/-- A projection bijective on physical vertices and edges has an inverse
that preserves the incidence data and the marked visits. -/
noncomputable def inverse (vertices : Function.Bijective P.vertexMap)
    (edges : Function.Bijective P.edgeMap) : Projection G H := by
  let verticesEquiv := Equiv.ofBijective P.vertexMap vertices
  let edgesEquiv := Equiv.ofBijective P.edgeMap edges
  have vertex (v : G.V) : P.vertexMap (verticesEquiv.symm v) = v := verticesEquiv.apply_symm_apply v
  have edge (e : G.E') : P.edgeMap (edgesEquiv.symm e) = e := edgesEquiv.apply_symm_apply e
  refine {
    vertexMap := verticesEquiv.symm
    edgeMap := edgesEquiv.symm
    visitMap := P.visitMap.symm
    source := ?_
    target := ?_
    label := ?_
    next := ?_
    dart := ?_
    phase := ?_
  }
  · intro e
    apply vertices.1
    rw [vertex, P.source, edge]
  · intro e
    apply vertices.1
    rw [vertex, P.target, edge]
  · intro e
    exact ((P.label (edgesEquiv.symm e)).symm).trans (congrArg G.label (edge e))
  · intro s
    apply P.visitMap.injective
    rw [P.visitMap.apply_symm_apply, P.next, P.visitMap.apply_symm_apply]
  · intro s
    have h := P.dart (P.visitMap.symm s)
    rw [P.visitMap.apply_symm_apply] at h
    refine Prod.ext ?_ (congrArg (fun d : Lit G.E' => d.2) h).symm
    exact edges.1 ((edge (G.dart s).1).trans (congrArg Prod.fst h).symm)
  · intro s
    exact ((P.phase (P.visitMap.symm s)).symm).trans (congrArg G.phase (P.visitMap.apply_symm_apply s))

theorem trans_inverse (vertices : Function.Bijective P.vertexMap)
    (edges : Function.Bijective P.edgeMap) : P.trans (P.inverse vertices edges) = id H :=
  equal_of_maps (funext (Equiv.ofBijective P.vertexMap vertices).symm_apply_apply)
    (funext (Equiv.ofBijective P.edgeMap edges).symm_apply_apply)
    (Equiv.ext P.visitMap.symm_apply_apply)

theorem inverse_trans (vertices : Function.Bijective P.vertexMap)
    (edges : Function.Bijective P.edgeMap) : (P.inverse vertices edges).trans P = id G :=
  equal_of_maps (funext (Equiv.ofBijective P.vertexMap vertices).apply_symm_apply)
    (funext (Equiv.ofBijective P.edgeMap edges).apply_symm_apply)
    (Equiv.ext P.visitMap.apply_symm_apply)

theorem inverse_vertex_injective (vertices : Function.Bijective P.vertexMap)
    (edges : Function.Bijective P.edgeMap) :
    Function.Injective (P.inverse vertices edges).vertexMap :=
  (Equiv.ofBijective P.vertexMap vertices).symm.injective

theorem inverse_edge_injective (vertices : Function.Bijective P.vertexMap)
    (edges : Function.Bijective P.edgeMap) :
    Function.Injective (P.inverse vertices edges).edgeMap :=
  (Equiv.ofBijective P.edgeMap edges).symm.injective

/-- Precomposition with a vertex and edge map that is injective on
edges preserves local injectivity of the following map. -/
theorem folded_trans (Q : Projection G K) (injective : Function.Injective P.edgeMap)
    (folded : Folded G.src G.dst Q.edgeMap) : Folded H.src H.dst (P.trans Q).edgeMap := by
  constructor
  · intro a b same site
    exact injective (folded.outgoing _ _ same
      (((P.source a).symm.trans (congrArg P.vertexMap site)).trans (P.source b)))
  · intro a b same site
    exact injective (folded.incoming _ _ same
      (((P.target a).symm.trans (congrArg P.vertexMap site)).trans (P.target b)))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.trans_inverse
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.inverse_trans
