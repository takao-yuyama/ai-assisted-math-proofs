import WellNestedWordProblem.RelativeSurfaceMaps.ElementaryOrigami
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiLoopInjection
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectionIsomorphism

/-! Factor an injective projection into essential folds followed by an immersion. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}

namespace EssentialFold

variable (F : EssentialFold H) (P : Projection H G)

theorem image_terminals (agree : P.dartMap F.first = P.dartMap F.second) :
    P.vertexMap F.firstTerminal = P.vertexMap F.secondTerminal := by
  rw [P.origin, P.origin, P.dartMap_flip, P.dartMap_flip, agree]

theorem separates_of_projection (agree : P.dartMap F.first = P.dartMap F.second) :
    F.vertices.SeparatesVisits (G := H) := by
  intro s t same phase
  apply P.visitMap.injective
  apply G.separated
  · exact (P.vertex s).symm.trans
      ((F.vertices.map_eq_of_terminal_eq P.vertexMap (fun _ => F.image_terminals P agree)
        same).trans (P.vertex t))
  · exact (P.phase s).trans (phase.trans (P.phase t).symm)

/-- The original projection descends through the named fold. -/
noncomputable def descend (agree : P.dartMap F.first = P.dartMap F.second) :
    Projection (F.fold (F.separates_of_projection P agree)).graph G where
  vertexMap v := P.vertexMap v.val
  edgeMap e := P.edgeMap e.val
  visitMap := P.visitMap
  source e :=
    (F.vertices.map_terminal P.vertexMap (fun _ => F.image_terminals P agree) _).trans (P.source e.val)
  target e :=
    (F.vertices.map_terminal P.vertexMap (fun _ => F.image_terminals P agree) _).trans (P.target e.val)
  label e := P.label e.val
  next s := P.next s
  dart s := by
    change (P.edgeMap (F.edges.terminal (H.dart s).1).val, (H.dart s).2) = G.dart (P.visitMap s)
    rw [F.edges.map_terminal P.edgeMap (fun _ => congrArg Prod.fst agree)]
    exact P.dart s
  phase s := P.phase s

theorem factorization (agree : P.dartMap F.first = P.dartMap F.second) :
    (F.fold (F.separates_of_projection P agree)).projection.trans (F.descend P agree) = P :=
  Projection.equal_of_maps
    (funext (F.vertices.map_terminal P.vertexMap (fun _ => F.image_terminals P agree)))
    (funext (F.edges.map_terminal P.edgeMap (fun _ => congrArg Prod.fst agree)))
    (Equiv.ext fun _ => rfl)

theorem fold_loopMap_bijective (sep : F.vertices.SeparatesVisits (G := H)) (u : H.V) :
    Function.Bijective ((F.fold sep).projection.loopMap u) :=
  F.origamiStep.fold_loopMap_bijective F.elementary_essential (F.elementary_separates sep) u

theorem fold_vertex_surjective (sep : F.vertices.SeparatesVisits (G := H)) :
    Function.Surjective (F.fold sep).projection.vertexMap :=
  F.origamiStep.vertex_surjective F.elementary_essential (F.elementary_separates sep)

theorem fold_edge_count (sep : F.vertices.SeparatesVisits (G := H)) :
    Nat.card (F.fold sep).graph.E' + 1 = Nat.card H.E' :=
  F.origamiStep.card_physical_edges F.elementary_essential (F.elementary_separates sep)

theorem descend_loopMap_injective (agree : P.dartMap F.first = P.dartMap F.second)
    (injective : ∀ u, Function.Injective (P.loopMap u)) (v : (F.fold
      (F.separates_of_projection P agree)).graph.V) :
    Function.Injective ((F.descend P agree).loopMap v) := by
  let sep : F.vertices.SeparatesVisits (G := H) := F.separates_of_projection P agree
  obtain ⟨u, rfl⟩ := F.fold_vertex_surjective sep v
  have only := injective u
  rw [← F.factorization P agree, Projection.loopMap_trans] at only
  intro x y eq
  obtain ⟨a, rfl⟩ := (F.fold_loopMap_bijective sep u).2 x
  obtain ⟨b, rfl⟩ := (F.fold_loopMap_bijective sep u).2 y
  exact congrArg ((F.fold sep).projection.loopMap u) (only eq)

end EssentialFold

/-- A finite sequence of essential folds presented with its composite. -/
inductive FoldingSequence : {H K : PeripheralGraph w} → Projection H K → Prop
  | nil (H : PeripheralGraph w) : FoldingSequence (Projection.id H)
  | cons {H K : PeripheralGraph w} (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))
      {Q : Projection (F.fold sep).graph K} (rest : FoldingSequence Q) :
      FoldingSequence ((F.fold sep).projection.trans Q)

namespace FoldingSequence

theorem loopMap_bijective {Q : Projection H G} (sequence : FoldingSequence Q) (u : H.V) :
    Function.Bijective (Q.loopMap u) := by
  induction sequence with
  | nil K =>
    rw [Projection.loopMap_id (G := K) u]
    exact Function.bijective_id
  | cons F sep rest ih =>
    rw [Projection.loopMap_trans]
    exact (ih _).comp (F.fold_loopMap_bijective sep u)

end FoldingSequence

namespace Projection

private theorem folded_of_distinct_darts (P : Projection H G)
    (noPair : ∀ a b : Lit H.E', initialEnd H.src H.dst a = initialEnd H.src H.dst b →
      P.dartMap a = P.dartMap b → a = b) : Folded H.src H.dst P.edgeMap := by
  constructor
  · intro a b image origin
    exact congrArg Prod.fst (noPair (a,true) (b,true) origin (Prod.ext image rfl))
  · intro a b image origin
    exact congrArg Prod.fst (noPair (a,false) (b,false) origin (Prod.ext image rfl))

private theorem factor_with_bound (fuel : ℕ) (H : PeripheralGraph w)
    (bound : Nat.card H.E' ≤ fuel) (P : Projection H G)
    (injective : ∀ u, Function.Injective (P.loopMap u)) :
    ∃ (K : PeripheralGraph w) (Q : Projection H K) (R : Projection K G),
      FoldingSequence Q ∧ Folded K.src K.dst R.edgeMap ∧ Q.trans R = P := by
  classical
  by_cases pair : ∃ a b : Lit H.E', a ≠ b ∧ initialEnd H.src H.dst a = initialEnd H.src H.dst b ∧
      P.dartMap a = P.dartMap b
  · obtain ⟨a, b, different, sameOrigin, image⟩ := pair
    have sameLabel : H.dartLabel a = H.dartLabel b := by
      exact Prod.ext ((P.label a.1).symm.trans
        ((congrArg G.label (congrArg Prod.fst image)).trans (P.label b.1)))
        (congrArg (fun d : Lit G.E' => d.2) image)
    let F : EssentialFold H := ⟨a, b, different, sameOrigin, sameLabel,
      P.distinct_terminals_of_loopMap_injective (injective _) different sameOrigin image⟩
    have agree : P.dartMap F.first = P.dartMap F.second := image
    let sep : F.vertices.SeparatesVisits (G := H) := F.separates_of_projection P agree
    have count := F.fold_edge_count sep
    have below : Nat.card (F.fold sep).graph.E' ≤ fuel - 1 := by omega
    have positive : 0 < fuel := by omega
    obtain ⟨K, Q, R, sequence, folded, factor⟩ := factor_with_bound (fuel - 1) (F.fold sep).graph
      below (F.descend P agree) (F.descend_loopMap_injective P agree injective)
    refine ⟨K, (F.fold sep).projection.trans Q, R, .cons F sep sequence, folded, ?_⟩
    rw [Projection.compose_assoc, factor, F.factorization P agree]
  · have noPair (a b : Lit H.E') (origin : initialEnd H.src H.dst a = initialEnd H.src H.dst b)
        (agrees : P.dartMap a = P.dartMap b) : a = b := by
      by_contra ne
      exact pair ⟨a, b, ne, origin, agrees⟩
    exact ⟨H, Projection.id H, P, .nil H, P.folded_of_distinct_darts noPair, P.id_trans⟩
termination_by fuel
decreasing_by omega

/-- A projection injective on all based loop groups is a finite sequence of
essential folds followed by a graph immersion. -/
theorem factor_through_essential_folds (P : Projection H G)
    (injective : ∀ u, Function.Injective (P.loopMap u)) :
    ∃ (K : PeripheralGraph w) (Q : Projection H K) (R : Projection K G),
      FoldingSequence Q ∧ Folded K.src K.dst R.edgeMap ∧ Q.trans R = P :=
  factor_with_bound (Nat.card H.E') H le_rfl P injective

end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.FoldingSequence.loopMap_bijective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.factor_through_essential_folds
