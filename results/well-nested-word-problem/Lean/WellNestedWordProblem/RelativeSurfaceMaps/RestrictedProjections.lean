import WellNestedWordProblem.RelativeSurfaceMaps.RestrictLoopGroups
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectionIsomorphism

/-! Restrict an essential graph projection on its source while
retaining the actual images of just the selected peripheral visits. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

/-- Select whole peripheral circuits without changing the underlying graph. -/
def selectVisits (G : PeripheralGraph w) (T : Set G.Visit)
    (invariant : ∀ s, s ∈ T ↔ G.next s ∈ T) : PeripheralGraph w where
  V := G.V
  E' := G.E'
  src := G.src
  dst := G.dst
  label := G.label
  Visit := T
  next := Equiv.subtypeEquiv G.next invariant
  dart s := G.dart s.val
  phase s := G.phase s.val
  step s := G.step s.val
  phase_next s := G.phase_next s.val
  dart_label s := G.dart_label s.val
  separated := fun site phase => Subtype.ext (G.separated site phase)

namespace Projection

variable {H G : PeripheralGraph w} (P : Projection H G)
variable (S : Set H.V) (closed : H.EdgeClosed S)

def regionVisits : Set G.Visit := {s | H.vertex (P.visitMap.symm s) ∈ S}

include closed in
theorem regionVisits_invariant (s : G.Visit) :
    s ∈ P.regionVisits S ↔ G.next s ∈ P.regionVisits S := by
  let r := P.visitMap.symm s
  have step : H.next r = P.visitMap.symm (G.next s) := by
    apply P.visitMap.injective
    exact (P.next r).trans ((congrArg G.next (P.visitMap.apply_symm_apply s)).trans
      (P.visitMap.apply_symm_apply (G.next s)).symm)
  change H.vertex r ∈ S ↔ H.vertex (P.visitMap.symm (G.next s)) ∈ S
  rw [← step]
  constructor
  · intro h
    exact (((H.restrict S closed).next ⟨r,h⟩).property)
  · intro h
    let v : (H.restrict S closed).Visit := ⟨H.next r,h⟩
    have prev : ((H.restrict S closed).next.symm v).val = r := Equiv.symm_apply_apply H.next r
    exact prev ▸ ((H.restrict S closed).next.symm v).property

/-- All labelled edges of the projected middle graph are available
after restriction, and retained visits still identify bijectively. -/
def restrictSource :
    Projection (H.restrict S closed) (G.selectVisits (P.regionVisits S) (P.regionVisits_invariant S closed)) where
  vertexMap u := P.vertexMap u.val
  edgeMap e := P.edgeMap e.val
  visitMap := Equiv.subtypeEquiv P.visitMap (fun s => by
    change H.vertex s ∈ S ↔ H.vertex (P.visitMap.symm (P.visitMap s)) ∈ S
    rw [Equiv.symm_apply_apply])
  source e := P.source e.val
  target e := P.target e.val
  label e := P.label e.val
  next s := Subtype.ext (P.next s.val)
  dart s := P.dart s.val
  phase s := P.phase s.val

theorem restrictSource_loopMap_injective
    (injective : ∀ v, Function.Injective (P.loopMap v)) (u : (H.restrict S closed).V) :
    Function.Injective ((P.restrictSource S closed).loopMap u) := by
  let J := H.restrict S closed
  let Q := P.restrictSource S closed
  have commute : Q.edgeHom = P.edgeHom.comp (FreeGroup.map (Subtype.val : J.E' → H.E')) := by
    apply FreeGroup.ext_hom
    intro e
    let name : J.E' → H.E' := Subtype.val
    change FreeGroup.lift (FreeGroup.of ∘ Q.edgeMap) (FreeGroup.of e) =
      P.edgeHom (FreeGroup.map name (FreeGroup.of e))
    have gen : FreeGroup.map name (FreeGroup.of e) = FreeGroup.of (name e) := FreeGroup.map.of
    have read : P.edgeHom (FreeGroup.of (name e)) = FreeGroup.of (P.edgeMap (name e)) :=
      FreeGroup.lift_apply_of
    exact FreeGroup.lift_apply_of.trans (read.symm.trans (congrArg P.edgeHom gen.symm))
  intro x y equal
  apply (H.restrictLoopMap_bijective S closed u).injective
  apply injective u.val
  apply Subtype.ext
  change (P.edgeHom.comp (FreeGroup.map (Subtype.val : J.E' → H.E'))) x.val =
    (P.edgeHom.comp (FreeGroup.map (Subtype.val : J.E' → H.E'))) y.val
  rw [← commute]
  exact congrArg Subtype.val equal

end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.restrictSource
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.restrictSource_loopMap_injective
