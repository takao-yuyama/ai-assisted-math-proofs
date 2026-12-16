import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection

/-! The edge and vertex incidence graphs of an origami on a
labelled peripheral graph. The closed classes are the reversed open classes. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open SimpleGraph WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

/-- An origami compatible with the oriented labels of a graph pair. -/
structure Origami (H : PeripheralGraph w) where
  openSetoid : Setoid (Lit H.E')
  open_label : ∀ {a b}, openSetoid.r a b → H.dartLabel a = H.dartLabel b

namespace Origami

variable {H : PeripheralGraph w} (A : Origami H)

def closedSetoid : Setoid (Lit H.E') where
  r a b := A.openSetoid.r (flip a) (flip b)
  iseqv := ⟨fun _ => A.openSetoid.iseqv.refl _, A.openSetoid.iseqv.symm, A.openSetoid.iseqv.trans⟩

abbrev Open := Quotient A.openSetoid
abbrev Closed := Quotient A.closedSetoid

def openClass (a : Lit H.E') : A.Open := Quotient.mk A.openSetoid a

def closedClass (a : Lit H.E') : A.Closed := Quotient.mk A.closedSetoid a

theorem openClass_surjective : Function.Surjective A.openClass :=
  Quotient.mk_surjective

theorem closedClass_surjective : Function.Surjective A.closedClass :=
  Quotient.mk_surjective

theorem closed_label {a b : Lit H.E'} (rel : A.closedSetoid.r a b) :
    H.dartLabel a = H.dartLabel b := by
  have eq : H.dartLabel (flip a) = H.dartLabel (flip b) := A.open_label rel
  simpa only [H.label_flip, opposite_twice] using congrArg opposite eq

/-- Reversing darts interchanges the two partitions. -/
def openClosed : A.Open ≃ A.Closed where
  toFun := Quotient.lift (A.closedClass ∘ flip) fun a b rel =>
    Quotient.sound (by
      change A.openSetoid.r (flip (flip a)) (flip (flip b))
      simpa only [flip_twice] using rel)
  invFun := Quotient.lift (A.openClass ∘ flip) fun _ _ rel => Quotient.sound rel
  left_inv c := Quotient.inductionOn c fun a => congrArg A.openClass (flip_twice a)
  right_inv c := Quotient.inductionOn c fun a => congrArg A.closedClass (flip_twice a)

@[simp] theorem openClosed_mk (a : Lit H.E') :
    A.openClosed (A.openClass a) = A.closedClass (flip a) := rfl

@[simp] theorem openClosed_symm_mk (a : Lit H.E') :
    A.openClosed.symm (A.closedClass a) = A.openClass (flip a) := rfl

def edgeIncidence : BipartiteIncidence A.Open A.Closed (Lit H.E') :=
  ⟨A.openClass, A.closedClass⟩

def vertexIncidence : BipartiteIncidence H.V A.Closed (Lit H.E') :=
  ⟨initialEnd H.src H.dst, A.closedClass⟩

abbrev EdgeComponent := A.edgeIncidence.Component
abbrev VertexComponent := A.vertexIncidence.Component

def edgeComponent (a : Lit H.E') : A.EdgeComponent :=
  A.edgeIncidence.leftComponent (A.openClass a)

def vertexComponent (v : H.V) : A.VertexComponent :=
  A.vertexIncidence.leftComponent v

theorem edgeComponent_surjective : Function.Surjective A.edgeComponent :=
  (A.edgeIncidence.leftComponent_surjective A.closedClass_surjective).comp A.openClass_surjective

theorem vertexComponent_surjective : Function.Surjective A.vertexComponent :=
  A.vertexIncidence.leftComponent_surjective A.closedClass_surjective

def Global : Prop :=
  ∀ a b, A.openSetoid.r a b →
    A.vertexComponent (initialEnd H.src H.dst a) = A.vertexComponent (initialEnd H.src H.dst b)

/-- Compare origins after deleting the particular physical dart (e). -/
def Local : Prop :=
  ∀ e a b, A.openSetoid.r e a → A.openSetoid.r e b →
    (A.vertexIncidence.without e).leftComponent (initialEnd H.src H.dst a) =
      (A.vertexIncidence.without e).leftComponent (initialEnd H.src H.dst b)

theorem global_of_local (loc : A.Local) : A.Global := by
  intro a b ab
  exact congrArg (ConnectedComponent.map (SimpleGraph.Hom.ofLE (A.vertexIncidence.without_le a)))
    (loc a a b (A.openSetoid.iseqv.refl a) ab)

/-- The two auxiliary graphs are forests and the local condition holds. -/
structure Essential : Prop where
  edgeForest : A.edgeIncidence.IsForest
  vertexForest : A.vertexIncidence.IsForest
  local_consistency : A.Local

/-- Label of an oriented edge of the quotient. -/
def edgeLabel : A.EdgeComponent → Direction E :=
  A.edgeIncidence.descend
    (Quotient.lift H.dartLabel fun _ _ h => A.open_label h)
    (Quotient.lift H.dartLabel fun _ _ h => A.closed_label h)
    (fun _ => rfl)

@[simp] theorem edgeLabel_mk (a : Lit H.E') :
    A.edgeLabel (A.edgeComponent a) = H.dartLabel a := rfl

private def swapNode : A.Open ⊕ A.Closed → A.Open ⊕ A.Closed :=
  Sum.elim (Sum.inr ∘ A.openClosed) (Sum.inl ∘ A.openClosed.symm)

private def swapEdges : A.edgeIncidence.graph →g A.edgeIncidence.graph where
  toFun := A.swapNode
  map_rel' := by
    intro u v adj
    obtain ⟨_, a, ⟨one, two⟩ | ⟨one, two⟩⟩ := adj
    · rw [← one, ← two]
      exact (A.edgeIncidence.edge_adj (flip a)).symm
    · rw [← one, ← two]
      exact A.edgeIncidence.edge_adj (flip a)

/-- The reversal of the quotient's oriented edges. -/
def reverseEdge : A.EdgeComponent → A.EdgeComponent :=
  ConnectedComponent.map A.swapEdges

@[simp] theorem reverseEdge_mk (a : Lit H.E') :
    A.reverseEdge (A.edgeComponent a) = A.edgeComponent (flip a) :=
  (A.edgeIncidence.edge_component (flip a)).symm

theorem reverseEdge_involutive : Function.Involutive A.reverseEdge := by
  intro c
  obtain ⟨a, rfl⟩ := A.edgeComponent_surjective c
  rw [A.reverseEdge_mk, A.reverseEdge_mk, flip_twice]

theorem edgeLabel_reverse (c : A.EdgeComponent) :
    A.edgeLabel (A.reverseEdge c) = opposite (A.edgeLabel c) := by
  obtain ⟨a, rfl⟩ := A.edgeComponent_surjective c
  rw [A.reverseEdge_mk, A.edgeLabel_mk, A.edgeLabel_mk, H.label_flip]

/-- In the labelled case, no dart is identified with its reverse. -/
theorem edgeComponent_flip_ne (a : Lit H.E') :
    A.edgeComponent (flip a) ≠ A.edgeComponent a := by
  intro eq
  exact opposite_ne (H.dartLabel a) (congrArg A.edgeLabel eq)

/-- Initial vertex of an oriented edge of the quotient. -/
def quotientOrigin (global : A.Global) : A.EdgeComponent → A.VertexComponent :=
  A.edgeIncidence.descend
    (Quotient.lift (A.vertexComponent ∘ initialEnd H.src H.dst) global)
    A.vertexIncidence.rightComponent
    A.vertexIncidence.edge_component

@[simp] theorem quotientOrigin_mk (global : A.Global) (a : Lit H.E') :
    A.quotientOrigin global (A.edgeComponent a) =
      A.vertexComponent (initialEnd H.src H.dst a) := rfl

/-- Distinct open-equivalent darts have distinct terminal vertices.
Consequently, when their origins agree their fold merges distinct vertices. -/
theorem terminal_ne_of_open (forest : A.vertexIncidence.IsForest)
    {a b : Lit H.E'} (ne : a ≠ b) (rel : A.openSetoid.r a b) :
    initialEnd H.src H.dst (flip a) ≠ initialEnd H.src H.dst (flip b) := by
  intro eq
  have closed : A.closedClass (flip a) = A.closedClass (flip b) :=
    Quotient.sound (by
      change A.openSetoid.r (flip (flip a)) (flip (flip b))
      simpa only [flip_twice] using rel)
  have same : flip a = flip b := forest.uniqueEdge (Prod.ext eq closed)
  exact ne (by simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip same)

end Origami
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.global_of_local
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.edgeComponent_flip_ne
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.terminal_ne_of_open
