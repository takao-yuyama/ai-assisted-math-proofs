import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotient
import Mathlib.Data.Setoid.Basic

/-! The trivial origami, used at the immersion end of a folding sequence. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (H : PeripheralGraph w)

/-- Every physical dart forms its own open class. -/
def trivial : Origami H where
  openSetoid := Setoid.ker (id : Lit H.E' → Lit H.E')
  open_label h := congrArg H.dartLabel h

def trivialOpenEquiv : (trivial H).Open ≃ Lit H.E' where
  toFun := Quotient.lift id fun _ _ eq => eq
  invFun := (trivial H).openClass
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv _ := rfl

def trivialClosedEquiv : (trivial H).Closed ≃ Lit H.E' where
  toFun := Quotient.lift id fun a b eq => by
    have same : flip a = flip b := eq
    change a = b
    simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip same
  invFun := (trivial H).closedClass
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv _ := rfl

noncomputable def trivialEdgeComponents : (trivial H).EdgeComponent ≃ Lit H.E' := by
  let A := trivial H
  let names := A.edgeIncidence.descend (trivialOpenEquiv H) (trivialClosedEquiv H) (fun _ => rfl)
  refine Equiv.ofBijective names ⟨?_, ?_⟩
  · intro c d equal
    obtain ⟨a, rfl⟩ := A.edgeComponent_surjective c
    obtain ⟨b, rfl⟩ := A.edgeComponent_surjective d
    exact congrArg A.edgeComponent (show a = b from equal)
  · intro a
    exact ⟨A.edgeComponent a, rfl⟩

@[simp] theorem trivialEdgeComponents_mk (a : Lit H.E') :
    trivialEdgeComponents H ((trivial H).edgeComponent a) = a := rfl

noncomputable def trivialVertexComponents : (trivial H).VertexComponent ≃ H.V := by
  let A := trivial H
  let names := A.vertexIncidence.descend id
    (initialEnd H.src H.dst ∘ trivialClosedEquiv H) (fun _ => rfl)
  refine Equiv.ofBijective names ⟨?_, ?_⟩
  · intro c d equal
    obtain ⟨v, rfl⟩ := A.vertexComponent_surjective c
    obtain ⟨u, rfl⟩ := A.vertexComponent_surjective d
    exact congrArg A.vertexComponent (show v = u from equal)
  · intro v
    exact ⟨A.vertexComponent v, rfl⟩

@[simp] theorem trivialVertexComponents_mk (v : H.V) :
    trivialVertexComponents H ((trivial H).vertexComponent v) = v := rfl

/-- The trivial origami gives a certificate at the immersion end of
a finite sequence of essential folds. -/
theorem trivial_essential : (trivial H).Essential := by
  have openCount := Nat.card_congr (trivialOpenEquiv H)
  have closedCount := Nat.card_congr (trivialClosedEquiv H)
  refine ⟨?_, ?_, ?_⟩
  · have edgeCount := Nat.card_congr (trivialEdgeComponents H)
    apply (trivial H).edgeIncidence.isForest_of_card_components_add_edges
    change Nat.card (trivial H).EdgeComponent + Nat.card (Lit H.E') =
      Nat.card (trivial H).Open + Nat.card (trivial H).Closed
    omega
  · have vertexCount := Nat.card_congr (trivialVertexComponents H)
    apply (trivial H).vertexIncidence.isForest_of_card_components_add_edges
    change Nat.card (trivial H).VertexComponent + Nat.card (Lit H.E') =
      Nat.card H.V + Nat.card (trivial H).Closed
    omega
  · intro e a b one two
    change e = a at one
    change e = b at two
    rw [← one, ← two]

theorem trivial_separates : (trivial H).SeparatesVisits := by
  intro a b same phase
  exact H.separated (congrArg (trivialVertexComponents H) same) phase

/-- The quotient by singleton classes is a graph isomorphism on the
underlying vertices and edges. The projection also identifies visits. -/
theorem trivial_projection_bijective :
    let A := trivial H
    let P := A.projection (A.global_of_local (trivial_essential H).local_consistency) (trivial_separates H)
    Function.Bijective P.vertexMap ∧ Function.Bijective P.edgeMap := by
  change Function.Bijective (trivial H).vertexComponent ∧ Function.Bijective (trivial H).positiveEdge
  refine ⟨⟨?_, (trivial H).vertexComponent_surjective⟩,
    ⟨?_, (trivial H).positiveEdge_surjective⟩⟩
  · intro a b same
    exact congrArg (trivialVertexComponents H) same
  · intro a b same
    have darts : (a,true) = (b,true) := congrArg (trivialEdgeComponents H ∘ Subtype.val) same
    exact congrArg Prod.fst darts

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.trivial_essential
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.trivial_projection_bijective
