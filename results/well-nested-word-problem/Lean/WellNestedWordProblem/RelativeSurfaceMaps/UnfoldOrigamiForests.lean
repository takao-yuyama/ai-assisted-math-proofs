import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldOrigamiClasses

/-! Both incidence forests in an origami lifted through one fold. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w}
variable (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))
variable (A : Origami (F.foldedGraph sep)) (essential : A.Essential)

noncomputable def unfoldedEdgeMap :
    BipartiteIncidence.Map (F.unfolded sep A essential).edgeIncidence A.edgeIncidence where
  left := F.unfoldedOpenMap sep A essential
  right := F.unfoldedClosedMap sep A essential
  edge := (F.foldProjection sep).dartMap
  left_edge := F.unfoldedOpenMap_mk sep A essential
  right_edge := F.unfoldedClosedMap_mk sep A essential

noncomputable def unfoldedVertexMap :
    BipartiteIncidence.Map (F.unfolded sep A essential).vertexIncidence A.vertexIncidence where
  left := (F.foldProjection sep).vertexMap
  right := F.unfoldedClosedMap sep A essential
  edge := (F.foldProjection sep).dartMap
  left_edge := (F.foldProjection sep).origin
  right_edge := F.unfoldedClosedMap_mk sep A essential

private theorem constant_on_pair {X Y Z : Type} {f : X → Y} (g : X → Z) {x y : X}
    (fibre : ∀ {a b}, f a = f b → a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (join : g x = g y) {a b : X} (same : f a = f b) : g a = g b := by
  rcases fibre same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact join
  · exact join.symm

private theorem edges_left_connected :
    let U := F.unfolded sep A essential
    U.edgeIncidence.leftComponent (U.openClass (flip F.first)) =
      U.edgeIncidence.leftComponent (U.openClass (flip F.second)) := by
  let B := (F.unfolded sep A essential).edgeIncidence
  exact (B.edge_component (flip F.first)).trans
    ((congrArg B.rightComponent (F.unfolded_closed_reverse sep A essential)).trans
      (B.edge_component (flip F.second)).symm)

private theorem edges_right_connected :
    let U := F.unfolded sep A essential
    U.edgeIncidence.rightComponent (U.closedClass F.first) =
      U.edgeIncidence.rightComponent (U.closedClass F.second) := by
  let B := (F.unfolded sep A essential).edgeIncidence
  exact (B.edge_component F.first).symm.trans
    ((congrArg B.leftComponent (F.unfolded_open_forward sep A essential)).trans
      (B.edge_component F.second))

private theorem vertices_left_connected :
    let U := F.unfolded sep A essential
    U.vertexComponent F.firstTerminal = U.vertexComponent F.secondTerminal := by
  let B := (F.unfolded sep A essential).vertexIncidence
  exact (B.edge_component (flip F.first)).trans
    ((congrArg B.rightComponent (F.unfolded_closed_reverse sep A essential)).trans
      (B.edge_component (flip F.second)).symm)

private theorem vertices_right_connected :
    let U := F.unfolded sep A essential
    U.vertexIncidence.rightComponent (U.closedClass F.first) =
      U.vertexIncidence.rightComponent (U.closedClass F.second) := by
  let B := (F.unfolded sep A essential).vertexIncidence
  exact (B.edge_component F.first).symm.trans
    ((congrArg B.leftComponent F.sameOrigin).trans (B.edge_component F.second))

noncomputable def unfoldedEdgeComponents : (F.unfolded sep A essential).EdgeComponent ≃ A.EdgeComponent :=
  Equiv.ofBijective (F.unfoldedEdgeMap sep A essential).componentMap
    ((F.unfoldedEdgeMap sep A essential).componentMap_bijective
      (F.unfoldedOpenMap_surjective sep A essential)
      (F.unfoldedClosedMap_surjective sep A essential)
      (F.folded_darts_surjective sep)
      (constant_on_pair _ (F.unfoldedOpenMap_cases sep A essential) (F.edges_left_connected sep A essential))
      (constant_on_pair _ (F.unfoldedClosedMap_cases sep A essential) (F.edges_right_connected sep A essential)))

noncomputable def unfoldedVertexComponents : (F.unfolded sep A essential).VertexComponent ≃ A.VertexComponent :=
  Equiv.ofBijective (F.unfoldedVertexMap sep A essential).componentMap
    ((F.unfoldedVertexMap sep A essential).componentMap_bijective
      (F.origamiStep.vertex_surjective F.elementary_essential (F.elementary_separates sep))
      (F.unfoldedClosedMap_surjective sep A essential)
      (F.folded_darts_surjective sep)
      (constant_on_pair _ (fun eq => (F.folded_vertices_eq_iff sep _ _).mp eq) (F.vertices_left_connected sep A essential))
      (constant_on_pair _ (F.unfoldedClosedMap_cases sep A essential) (F.vertices_right_connected sep A essential)))

@[simp] theorem unfoldedEdgeComponents_mk (d : Lit H.E') :
    F.unfoldedEdgeComponents sep A essential ((F.unfolded sep A essential).edgeComponent d) =
      A.edgeComponent ((F.foldProjection sep).dartMap d) :=
  congrArg A.edgeIncidence.leftComponent (F.unfoldedOpenMap_mk sep A essential d)

@[simp] theorem unfoldedVertexComponents_mk (x : H.V) :
    F.unfoldedVertexComponents sep A essential ((F.unfolded sep A essential).vertexComponent x) =
      A.vertexComponent ((F.foldProjection sep).vertexMap x) := rfl

private theorem card_folded_darts : Nat.card (Lit (F.foldedGraph sep).E') + 2 = Nat.card (Lit H.E') := by
  have count := F.origamiStep.card_physical_edges F.elementary_essential (F.elementary_separates sep)
  change Nat.card (F.foldedGraph sep).E' + 1 = Nat.card H.E' at count
  simp only [Lit, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

/-- The lifted edge relation has no cycles, including parallel physical edges. -/
theorem unfolded_edge_forest : (F.unfolded sep A essential).edgeIncidence.IsForest := by
  have target : Nat.card A.EdgeComponent + Nat.card (Lit (F.foldedGraph sep).E') =
      Nat.card A.Open + Nat.card A.Closed :=
    A.edgeIncidence.card_components_add_edges essential.edgeForest
  have comps := Nat.card_congr (F.unfoldedEdgeComponents sep A essential)
  have darts := F.card_folded_darts sep
  have opens := F.card_unfolded_open sep A essential
  have closed := F.card_unfolded_closed sep A essential
  apply (F.unfolded sep A essential).edgeIncidence.isForest_of_card_components_add_edges
  change Nat.card (F.unfolded sep A essential).EdgeComponent + Nat.card (Lit H.E') =
    Nat.card (F.unfolded sep A essential).Open + Nat.card (F.unfolded sep A essential).Closed
  omega

/-- The lifted vertex relation has no cycles, including parallel physical edges. -/
theorem unfolded_vertex_forest : (F.unfolded sep A essential).vertexIncidence.IsForest := by
  have target : Nat.card A.VertexComponent + Nat.card (Lit (F.foldedGraph sep).E') =
      Nat.card (F.foldedGraph sep).V + Nat.card A.Closed :=
    A.vertexIncidence.card_components_add_edges essential.vertexForest
  have comps := Nat.card_congr (F.unfoldedVertexComponents sep A essential)
  have darts := F.card_folded_darts sep
  have vertices : Nat.card (F.foldedGraph sep).V + 1 = Nat.card H.V :=
    F.origamiStep.card_vertices F.elementary_essential (F.elementary_separates sep)
  have classes := F.card_unfolded_closed sep A essential
  apply (F.unfolded sep A essential).vertexIncidence.isForest_of_card_components_add_edges
  change Nat.card (F.unfolded sep A essential).VertexComponent + Nat.card (Lit H.E') =
    Nat.card H.V + Nat.card (F.unfolded sep A essential).Closed
  omega

theorem unfolded_separates (separated : A.SeparatesVisits) :
    (F.unfolded sep A essential).SeparatesVisits := by
  intro s t same phase
  apply separated
  · have sites := congrArg (F.unfoldedVertexComponents sep A essential) same
    rw [F.unfoldedVertexComponents_mk, F.unfoldedVertexComponents_mk] at sites
    exact (congrArg A.vertexComponent ((F.foldProjection sep).vertex s).symm).trans
      (sites.trans (congrArg A.vertexComponent ((F.foldProjection sep).vertex t)))
  · exact phase

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded_edge_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded_vertex_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded_separates
