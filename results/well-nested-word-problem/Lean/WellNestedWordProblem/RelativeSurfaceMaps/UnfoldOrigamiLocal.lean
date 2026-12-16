import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldOrigamiForests

/-! Local consistency after unfolding one physical pair of darts. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w}
variable (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))
variable (A : Origami (F.foldedGraph sep)) (essential : A.Essential)

noncomputable abbrev unfoldedWithout (d : Lit (F.foldedGraph sep).E') :=
  (F.unfoldedVertexMap sep A essential).withoutImage d

private theorem left_join {e : Lit (F.foldedGraph sep).E'} (survives : e ≠ F.reverseImage sep) :
    (F.unfoldedWithout sep A essential e).graph.Reachable
      (.inl F.firstTerminal) (.inl F.secondTerminal) := by
  let B := F.unfoldedWithout sep A essential e
  have first := (B.edge_adj ⟨flip F.first, fun h => survives h.symm⟩).reachable
  have second := (B.edge_adj ⟨flip F.second, fun h => survives
    (h.symm.trans (F.folded_reverse_second sep))⟩).reachable
  have joined := F.unfolded_closed_reverse sep A essential
  change B.graph.Reachable (.inl F.firstTerminal)
    (.inr ((F.unfolded sep A essential).closedClass (flip F.first))) at first
  rw [joined] at first
  exact first.trans second.symm

private theorem right_join {e : Lit (F.foldedGraph sep).E'} (survives : e ≠ F.forwardImage sep) :
    (F.unfoldedWithout sep A essential e).graph.Reachable
      (.inr ((F.unfolded sep A essential).closedClass F.first))
      (.inr ((F.unfolded sep A essential).closedClass F.second)) := by
  let B := F.unfoldedWithout sep A essential e
  have first := (B.edge_adj ⟨F.first, fun h => survives h.symm⟩).reachable
  have second := (B.edge_adj ⟨F.second, fun h => survives
    (h.symm.trans (F.folded_forward_second sep))⟩).reachable
  change B.graph.Reachable (.inl (initialEnd H.src H.dst F.first))
    (.inr ((F.unfolded sep A essential).closedClass F.first)) at first
  rw [F.sameOrigin] at first
  exact first.symm.trans second

private theorem left_fibre_without (e : Lit (F.foldedGraph sep).E') {x y : H.V}
    (same : (F.foldProjection sep).vertexMap x = (F.foldProjection sep).vertexMap y)
    (available : e ≠ F.reverseImage sep ∨ (F.foldProjection sep).vertexMap x ≠ F.mergedVertex sep) :
    (F.unfoldedWithout sep A essential e).graph.Reachable (.inl x) (.inl y) := by
  rcases (F.folded_vertices_eq_iff sep x y).mp same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Reachable.rfl
  · exact F.left_join sep A essential (available.resolve_right (fun h => h rfl))
  · exact (F.left_join sep A essential (available.resolve_right
      (fun h => h (F.folded_terminal_second sep)))).symm

private theorem right_fibre_without (e : Lit (F.foldedGraph sep).E')
    {c d : (F.unfolded sep A essential).Closed}
    (same : F.unfoldedClosedMap sep A essential c = F.unfoldedClosedMap sep A essential d)
    (available : e ≠ F.forwardImage sep ∨
      F.unfoldedClosedMap sep A essential c ≠ A.closedClass (F.forwardImage sep)) :
    (F.unfoldedWithout sep A essential e).graph.Reachable (.inr c) (.inr d) := by
  rcases F.unfoldedClosedMap_cases sep A essential same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Reachable.rfl
  · exact F.right_join sep A essential (available.resolve_right (fun h =>
      h (F.unfoldedClosedMap_mk sep A essential F.first)))
  · exact (F.right_join sep A essential (available.resolve_right (fun h =>
      h ((F.unfoldedClosedMap_mk sep A essential F.second).trans
        (congrArg A.closedClass (F.folded_forward_second sep)))))).symm

/-- The only fibres which can disconnect are at the split vertex over
the reverse dart and the split closed class over the forward dart. -/
theorem lift_removed_walk (e : Lit (F.foldedGraph sep).E')
    {x y : (F.foldedGraph sep).V ⊕ A.Closed}
    (p : (A.vertexIncidence.without e).graph.Walk x y)
    (left : e ≠ F.reverseImage sep ∨ Sum.inl (F.mergedVertex sep) ∉ p.support)
    (right : e ≠ F.forwardImage sep ∨ Sum.inr (A.closedClass (F.forwardImage sep)) ∉ p.support)
    {u v : H.V ⊕ (F.unfolded sep A essential).Closed}
    (near : (F.unfoldedVertexMap sep A essential).node u = x)
    (far : (F.unfoldedVertexMap sep A essential).node v = y) :
    (F.unfoldedWithout sep A essential e).graph.Reachable u v := by
  let M := F.unfoldedVertexMap sep A essential
  apply (M.withoutMap e).reachable_along_sides
    (M.withoutMap_edge_surjective (F.folded_darts_surjective sep) e) p _ _ near far
  · intro a b same used
    apply F.left_fibre_without sep A essential e same
    refine left.imp_right (fun missing sameNode => missing ?_)
    change Sum.inl ((F.foldProjection sep).vertexMap a) ∈ p.support at used
    exact sameNode ▸ used
  · intro a b same used
    apply F.right_fibre_without sep A essential e same
    refine right.imp_right (fun missing sameNode => missing ?_)
    change Sum.inr (F.unfoldedClosedMap sep A essential a) ∈ p.support at used
    exact sameNode ▸ used

private theorem side_route_reachable {d : Lit H.E'} {side : Bool}
    (route : F.SideRoute sep A d side) :
    (F.unfoldedWithout sep A essential (F.reverseImage sep)).graph.Reachable
      (.inl (initialEnd H.src H.dst d)) (.inl (F.sideVertex side)) := by
  cases route with
  | atVertex site =>
    rw [site]
  | via port kept site tail avoids =>
    have lifted := F.lift_removed_walk sep A essential (F.reverseImage sep) tail
      (Or.inr avoids) (Or.inl (F.forward_ne_reverse sep).symm)
      (u := .inr ((F.unfolded sep A essential).closedClass port))
      (v := .inl (initialEnd H.src H.dst d))
      (congrArg Sum.inr (F.unfoldedClosedMap_mk sep A essential port))
      (congrArg Sum.inl ((F.foldProjection sep).origin d))
    let B := F.unfoldedWithout sep A essential (F.reverseImage sep)
    have crossing : B.graph.Reachable (.inl (initialEnd H.src H.dst port))
        (.inr ((F.unfolded sep A essential).closedClass port)) :=
      (B.edge_adj ⟨port, kept⟩).reachable
    rw [site] at crossing
    exact lifted.symm.trans crossing.symm

private theorem forward_route_reachable (d : Lit H.E')
    (same : A.openSetoid.r (F.forwardImage sep) ((F.foldProjection sep).dartMap d)) :
    (F.unfoldedWithout sep A essential (F.forwardImage sep)).graph.Reachable
      (.inl (initialEnd H.src H.dst F.first)) (.inl (initialEnd H.src H.dst d)) := by
  classical
  let e := F.forwardImage sep
  have reached : (A.vertexIncidence.without e).graph.Reachable (A.VertexNode e)
      (A.VertexNode ((F.foldProjection sep).dartMap d)) :=
    ConnectedComponent.exact (essential.local_consistency e _ _ (A.openSetoid.iseqv.refl _) same)
  obtain ⟨walk⟩ := reached
  have miss : Sum.inr (A.closedClass e) ∉ walk.support := by
    intro used
    exact A.vertexIncidence.separated_without essential.vertexForest e
      (walk.takeUntil _ used).reachable
  exact F.lift_removed_walk sep A essential e walk
    (Or.inl (F.forward_ne_reverse sep)) (Or.inr miss)
    (congrArg Sum.inl ((F.foldProjection sep).origin F.first))
    (congrArg Sum.inl ((F.foldProjection sep).origin d))

private theorem target_open_rel {d e : Lit H.E'}
    (h : (F.unfolded sep A essential).openSetoid.r d e) :
    A.openSetoid.r ((F.foldProjection sep).dartMap d) ((F.foldProjection sep).dartMap e) := by
  have img := congrArg (F.unfoldedOpenMap sep A essential) (Quotient.sound h)
  exact Quotient.exact ((F.unfoldedOpenMap_mk sep A essential d).symm.trans
    (img.trans (F.unfoldedOpenMap_mk sep A essential e)))

/-- The lifted origami satisfies local consistency. In the reverse class
the two origin paths are lifted to the same one of the original vertices. -/
theorem unfolded_local : (F.unfolded sep A essential).Local := by
  intro e a b ea eb
  apply ConnectedComponent.sound
  apply Reachable.mono' ((F.unfoldedVertexMap sep A essential).withoutImage_le e)
  have first := F.target_open_rel sep A essential ea
  have second := F.target_open_rel sep A essential eb
  let image := (F.foldProjection sep).dartMap e
  change (F.unfoldedWithout sep A essential image).graph.Reachable
    (.inl (initialEnd H.src H.dst a)) (.inl (initialEnd H.src H.dst b))
  by_cases reversed : image = F.reverseImage sep
  · have base : A.openClass image = F.reverseClass sep A := congrArg A.openClass reversed
    have ha : A.openClass ((F.foldProjection sep).dartMap a) = F.reverseClass sep A :=
      (Quotient.sound first).symm.trans base
    have hb : A.openClass ((F.foldProjection sep).dartMap b) = F.reverseClass sep A :=
      (Quotient.sound second).symm.trans base
    have sameKey := ((F.unfolded_rel_iff sep A essential _ _).mp ea).symm.trans
      ((F.unfolded_rel_iff sep A essential _ _).mp eb)
    rw [F.unfoldKey_of_split sep A essential a ha, F.unfoldKey_of_split sep A essential b hb] at sameKey
    have sameSide := Sum.inr.inj sameKey
    have left := F.side_route_reachable sep A essential (F.sideRoute sep A essential a ha).2
    have right := F.side_route_reachable sep A essential (F.sideRoute sep A essential b hb).2
    change F.dartSide sep A essential a ha = F.dartSide sep A essential b hb at sameSide
    change (F.unfoldedWithout sep A essential (F.reverseImage sep)).graph.Reachable
      (.inl (initialEnd H.src H.dst a)) (.inl (F.sideVertex (F.dartSide sep A essential a ha))) at left
    rw [sameSide] at left
    rw [reversed]
    exact left.trans right.symm
  · by_cases forward : image = F.forwardImage sep
    · change A.openSetoid.r image ((F.foldProjection sep).dartMap a) at first
      change A.openSetoid.r image ((F.foldProjection sep).dartMap b) at second
      rw [forward] at first second
      rw [forward]
      exact (F.forward_route_reachable sep A essential a first).symm.trans
        (F.forward_route_reachable sep A essential b second)
    · have h : (A.vertexIncidence.without image).graph.Reachable
          (A.VertexNode ((F.foldProjection sep).dartMap a))
          (A.VertexNode ((F.foldProjection sep).dartMap b)) :=
        ConnectedComponent.exact (essential.local_consistency image _ _ first second)
      obtain ⟨walk⟩ := h
      exact F.lift_removed_walk sep A essential image walk (Or.inl reversed) (Or.inl forward)
        (congrArg Sum.inl ((F.foldProjection sep).origin a))
        (congrArg Sum.inl ((F.foldProjection sep).origin b))

theorem unfolded_essential : (F.unfolded sep A essential).Essential :=
  ⟨F.unfolded_edge_forest sep A essential, F.unfolded_vertex_forest sep A essential,
    F.unfolded_local sep A essential⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded_local
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded_essential
