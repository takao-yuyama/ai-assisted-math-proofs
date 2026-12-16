import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotientIsomorphism
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiProjectionTests
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiTrivial
import WellNestedWordProblem.RelativeSurfaceMaps.StallingsFactorization
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldOrigamiLocal

/-! The labelled peripheral-graph form of Wilton's origami
characterization of injectivity on fundamental groups. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

namespace EssentialFold

variable {H : PeripheralGraph w} (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))
variable (A : Origami (F.foldedGraph sep)) (essential : A.Essential) (separated : A.SeparatesVisits)

private abbrev sourceGlobal :=
  (F.unfolded sep A essential).global_of_local (F.unfolded_local sep A essential)

private abbrev targetGlobal := A.global_of_local essential.local_consistency

/-- Reversing an essential fold lifts an essential origami and gives an
isomorphism of the two quotients commuting with the marked projection. -/
theorem unfolded_quotient_isomorphism :
    ∃ R : Projection
      ((F.unfolded sep A essential).quotient (F.sourceGlobal sep A essential)
        (F.unfolded_separates sep A essential separated))
      (A.quotient (F.targetGlobal sep A essential) separated),
      Function.Bijective R.vertexMap ∧ Function.Bijective R.edgeMap ∧
        ((F.unfolded sep A essential).projection (F.sourceGlobal sep A essential)
          (F.unfolded_separates sep A essential separated)).trans R =
        (F.foldProjection sep).trans (A.projection (F.targetGlobal sep A essential) separated) :=
  Origami.quotient_isomorphism_of_components (F.foldProjection sep) (F.sourceGlobal sep A essential)
    (F.unfolded_separates sep A essential separated) (F.targetGlobal sep A essential) separated
    (F.unfoldedVertexComponents sep A essential) (F.unfoldedEdgeComponents sep A essential)
    (F.unfoldedVertexComponents_mk sep A essential) (F.unfoldedEdgeComponents_mk sep A essential)

end EssentialFold

namespace Projection

variable {H G : PeripheralGraph w}

/-- An essential origami gives a marked quotient through which the
projection factors by a locally injective graph map. -/
def CompatibleOrigami (P : Projection H G) (A : Origami H) : Prop :=
  ∃ (essential : A.Essential) (separated : A.SeparatesVisits)
    (after : Projection (A.quotient (A.global_of_local essential.local_consistency) separated) G),
    Folded (A.quotient (A.global_of_local essential.local_consistency) separated).src
      (A.quotient (A.global_of_local essential.local_consistency) separated).dst after.edgeMap ∧
      (A.projection (A.global_of_local essential.local_consistency) separated).trans after = P

theorem compatible_trivial (P : Projection H G) (folded : Folded H.src H.dst P.edgeMap) :
    P.CompatibleOrigami (Origami.trivial H) := by
  let p := (Origami.trivial H).projection
    ((Origami.trivial H).global_of_local (Origami.trivial_essential H).local_consistency)
    (Origami.trivial_separates H)
  obtain ⟨vertices, edges⟩ := Origami.trivial_projection_bijective H
  have v : Function.Bijective p.vertexMap := vertices
  have e : Function.Bijective p.edgeMap := edges
  let after := (p.inverse v e).trans P
  refine ⟨Origami.trivial_essential H, Origami.trivial_separates H, after, ?_, ?_⟩
  · exact (p.inverse v e).folded_trans P (p.inverse_edge_injective v e) folded
  · change p.trans ((p.inverse v e).trans P) = P
    rw [← compose_assoc, p.trans_inverse]
    exact P.id_trans

/-- The three component tests are equivalent to factoring through an
essential origami and a locally injective projection. -/
theorem compatibleOrigami_iff_projection_tests (P : Projection H G) (A : Origami H) :
    P.CompatibleOrigami A ↔ A.Essential ∧ A.ProjectionTests P := by
  constructor
  · rintro ⟨essential, separated, after, folded, rfl⟩
    let global := A.global_of_local essential.local_consistency
    let Q := A.quotient global separated
    have locally_inj {x y : Lit Q.E'} (image : after.dartMap x = after.dartMap y)
        (origin : initialEnd Q.src Q.dst x = initialEnd Q.src Q.dst y) : x = y := by
      rcases x with ⟨a,s⟩
      rcases y with ⟨b,t⟩
      have signs : s = t := congrArg Prod.snd image
      subst t
      have edges : after.edgeMap a = after.edgeMap b := congrArg Prod.fst image
      cases s
      · exact Prod.ext (folded.incoming _ _ edges origin) rfl
      · exact Prod.ext (folded.outgoing _ _ edges origin) rfl
    refine ⟨essential, ⟨?_, ?_, ?_⟩⟩
    · intro a b eq
      exact congrArg after.vertexMap eq
    · intro a b eq
      exact congrArg after.dartMap ((A.quotientDart_eq_iff a b).mpr eq)
    · intro a b image site
      have based : initialEnd Q.src Q.dst (A.quotientDart a) = initialEnd Q.src Q.dst (A.quotientDart b) :=
        (A.origin_quotientDart global a).trans (site.trans (A.origin_quotientDart global b).symm)
      exact (A.quotientDart_eq_iff a b).mp (locally_inj image based)
  · rintro ⟨essential, tests⟩
    obtain ⟨R, folded, factored⟩ := A.factor_of_projection_tests P essential tests
    exact ⟨essential, A.separates_of_vertex_factor P tests.vertices, R, folded, factored⟩

theorem loopMap_injective_of_compatibleOrigami (P : Projection H G) {A : Origami H}
    (compatible : P.CompatibleOrigami A) (u : H.V) : Function.Injective (P.loopMap u) := by
  obtain ⟨essential, separated, after, folded, rfl⟩ := compatible
  exact A.factor_loopMap_injective essential separated after folded u

end Projection

namespace EssentialFold

variable {H G : PeripheralGraph w}

theorem compatible_through_fold (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))
    (P : Projection (F.foldedGraph sep) G) (found : ∃ A, P.CompatibleOrigami A) :
    ∃ A, ((F.foldProjection sep).trans P).CompatibleOrigami A := by
  obtain ⟨A, essential, separated, after, folded, factor⟩ := found
  obtain ⟨R, _, edges, commute⟩ := F.unfolded_quotient_isomorphism sep A essential separated
  refine ⟨F.unfolded sep A essential, F.unfolded_essential sep A essential,
    F.unfolded_separates sep A essential separated, R.trans after, R.folded_trans after edges.injective folded, ?_⟩
  rw [← Projection.compose_assoc, commute, Projection.compose_assoc, factor]

end EssentialFold

namespace FoldingSequence

variable {H K G : PeripheralGraph w} {Q : Projection H K}

theorem compatible_trans (sequence : FoldingSequence Q) (R : Projection K G)
    (folded : Folded K.src K.dst R.edgeMap) :
    ∃ A, (Q.trans R).CompatibleOrigami A := by
  induction sequence with
  | nil K =>
    exact ⟨Origami.trivial K, by simpa only [Projection.id_trans] using R.compatible_trivial folded⟩
  | cons F sep rest ih =>
    rw [Projection.compose_assoc]
    exact F.compatible_through_fold sep _ (ih R folded)

end FoldingSequence

/-- For a projection preserving marked peripheral visits, injectivity on
the based loop groups is equivalent to admitting a compatible essential origami. -/
theorem Projection.loopMap_injective_iff_exists_compatibleOrigami {H G : PeripheralGraph w} (P : Projection H G) :
    (∀ u, Function.Injective (P.loopMap u)) ↔ ∃ A, P.CompatibleOrigami A := by
  constructor
  · intro injective
    obtain ⟨K, Q, R, sequence, folded, rfl⟩ := P.factor_through_essential_folds injective
    exact sequence.compatible_trans R folded
  · rintro ⟨A, compatible⟩ u
    exact P.loopMap_injective_of_compatibleOrigami compatible u

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded_quotient_isomorphism
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.compatibleOrigami_iff_projection_tests
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.loopMap_injective_iff_exists_compatibleOrigami
