import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectionIsomorphism

/-! Compatibility of a labelled origami can be checked on its
incidence components and the original darts. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}

namespace Origami

/-- The vertex and edge identifications commute with the projection.
Darts over the same image and vertex component belong to one edge component. -/
structure ProjectionTests (A : Origami H) (P : Projection H G) : Prop where
  vertices : P.vertexMap.FactorsThrough A.vertexComponent
  darts : P.dartMap.FactorsThrough A.edgeComponent
  local_darts : ∀ {a b}, P.dartMap a = P.dartMap b →
    A.vertexComponent (initialEnd H.src H.dst a) = A.vertexComponent (initialEnd H.src H.dst b) →
      A.edgeComponent a = A.edgeComponent b

variable (A : Origami H) (P : Projection H G)

theorem separates_of_vertex_factor (factor : P.vertexMap.FactorsThrough A.vertexComponent) :
    A.SeparatesVisits := by
  intro s t site phase
  apply P.visitMap.injective
  exact G.separated ((P.vertex s).symm.trans ((factor site).trans (P.vertex t)))
    ((P.phase s).trans (phase.trans (P.phase t).symm))

private theorem positive_eq_of_components {e f : H.E'}
    (same : A.edgeComponent (e,true) = A.edgeComponent (f,true)) :
    A.positiveEdge e = A.positiveEdge f := Subtype.ext same

theorem quotientDart_eq_iff (a b : Lit H.E') :
    A.quotientDart a = A.quotientDart b ↔ A.edgeComponent a = A.edgeComponent b := by
  constructor
  · intro eq
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    have signs : i = j := congrArg Prod.snd eq
    subst j
    have pos : A.edgeComponent (a,true) = A.edgeComponent (b,true) :=
      congrArg Subtype.val (congrArg Prod.fst eq)
    cases i
    · change A.edgeComponent (flip (a,true)) = A.edgeComponent (flip (b,true))
      simpa only [A.reverseEdge_mk] using congrArg A.reverseEdge pos
    · exact pos
  · intro eq
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    have signs : i = j := congrArg Prod.snd ((A.edgeLabel_mk (a,i)).symm.trans
      ((congrArg A.edgeLabel eq).trans (A.edgeLabel_mk (b,j))))
    subst j
    refine Prod.ext (A.positive_eq_of_components ?_) rfl
    cases i
    · have h := congrArg A.reverseEdge eq
      rw [A.reverseEdge_mk, A.reverseEdge_mk] at h
      exact h
    · exact eq

/-- The pointwise compatibility tests give a locally injective map
from the actual origami quotient. -/
theorem factor_of_projection_tests (essential : A.Essential) (tests : A.ProjectionTests P) :
    let separated : A.SeparatesVisits := A.separates_of_vertex_factor P tests.vertices
    let global : A.Global := A.global_of_local essential.local_consistency
    ∃ R : Projection (A.quotient global separated) G,
      Folded (A.quotient global separated).src (A.quotient global separated).dst R.edgeMap ∧
        (A.projection global separated).trans R = P := by
  intro separated global
  let v := P.vertexMap ∘ Function.surjInv A.vertexComponent_surjective
  let e := P.edgeMap ∘ Function.surjInv A.positiveEdge_surjective
  have vertex (x : H.V) : v (A.vertexComponent x) = P.vertexMap x :=
    tests.vertices (Function.surjInv_eq A.vertexComponent_surjective (A.vertexComponent x))
  have edge (x : H.E') : e (A.positiveEdge x) = P.edgeMap x := by
    let a := Function.surjInv A.positiveEdge_surjective (A.positiveEdge x)
    have same : A.positiveEdge a = A.positiveEdge x :=
      Function.surjInv_eq A.positiveEdge_surjective (A.positiveEdge x)
    exact congrArg Prod.fst (tests.darts (a := (a,true)) (b := (x,true))
      (congrArg Subtype.val same))
  let Q := A.quotient global separated
  let R : Projection Q G := {
    vertexMap := v
    edgeMap := e
    visitMap := P.visitMap
    source c := by
      obtain ⟨k, rfl⟩ := A.positiveEdge_surjective c
      change v (A.quotientSource global (A.positiveEdge k)) = G.src (e (A.positiveEdge k))
      rw [A.source_positiveEdge, vertex, edge]
      exact P.source k
    target c := by
      obtain ⟨k, rfl⟩ := A.positiveEdge_surjective c
      change v (A.quotientTarget global (A.positiveEdge k)) = G.dst (e (A.positiveEdge k))
      rw [A.target_positiveEdge, vertex, edge]
      exact P.target k
    label c := by
      obtain ⟨k, rfl⟩ := A.positiveEdge_surjective c
      change G.label (e (A.positiveEdge k)) = (A.edgeLabel (A.edgeComponent (k,true))).1
      rw [edge, A.edgeLabel_mk]
      exact P.label k
    next := P.next
    phase := P.phase
    dart s := by
      change (e (A.positiveEdge (H.dart s).1),(H.dart s).2) = G.dart (P.visitMap s)
      rw [edge]
      exact P.dart s
  }
  have folded : Folded Q.src Q.dst R.edgeMap := by
    constructor
    · intro x y same site
      obtain ⟨a, rfl⟩ := A.positiveEdge_surjective x
      obtain ⟨b, rfl⟩ := A.positiveEdge_surjective y
      change e (A.positiveEdge a) = e (A.positiveEdge b) at same
      change A.quotientSource global (A.positiveEdge a) = A.quotientSource global (A.positiveEdge b) at site
      rw [edge, edge] at same
      rw [A.source_positiveEdge, A.source_positiveEdge] at site
      exact A.positive_eq_of_components (tests.local_darts (a := (a,true)) (b := (b,true))
        (Prod.ext same rfl) site)
    · intro x y same site
      obtain ⟨a, rfl⟩ := A.positiveEdge_surjective x
      obtain ⟨b, rfl⟩ := A.positiveEdge_surjective y
      change e (A.positiveEdge a) = e (A.positiveEdge b) at same
      change A.quotientTarget global (A.positiveEdge a) = A.quotientTarget global (A.positiveEdge b) at site
      rw [edge, edge] at same
      rw [A.target_positiveEdge, A.target_positiveEdge] at site
      have eq := tests.local_darts (a := (a,false)) (b := (b,false)) (Prod.ext same rfl) site
      have flipped := congrArg A.reverseEdge eq
      rw [A.reverseEdge_mk, A.reverseEdge_mk] at flipped
      exact A.positive_eq_of_components flipped
  exact ⟨R, folded, Projection.equal_of_maps (funext vertex) (funext edge) (Equiv.ext fun _ => rfl)⟩

end Origami
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.factor_of_projection_tests
