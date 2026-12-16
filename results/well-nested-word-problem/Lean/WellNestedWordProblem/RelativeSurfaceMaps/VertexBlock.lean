import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralIncidences

/-! Vertex blocks over the labelled rose of a peripheral multiword. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

open SimpleGraph WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

/-- A block retains occurrences of the peripheral turns, physical darts,
and both partitions on those darts. The vertex set indexes the local
Whitehead graphs before taking the origami quotient. -/
structure VertexBlock {I E : Type} (w : Multiword I E) where
  Vertex : Type
  Dart : Type
  Open : Type
  Closed : Type
  phases : Finset (Tag w)
  site : phases → Vertex
  origin : Dart → Vertex
  label : Dart → Direction E
  owner : Active phases → Dart
  openClass : Dart → Open
  closedClass : Dart → Closed
  site_onto : Function.Surjective site
  owner_onto : Function.Surjective owner
  open_onto : Function.Surjective openClass
  closed_onto : Function.Surjective closedClass
  flag_origin : ∀ f, origin (owner f) = site ⟨f.val.1,f.property⟩
  flag_label : ∀ f, label (owner f) = turnGerm (cyclicNext w) (cyclicDir w) f.val
  open_label : label.FactorsThrough openClass
  closed_label : label.FactorsThrough closedClass
  vertex_connected : (BipartiteIncidence.mk origin closedClass).graph.Connected
  vertex_forest : (BipartiteIncidence.mk origin closedClass).IsForest
  edge_forest : (BipartiteIncidence.mk openClass closedClass).IsForest
  local_consistency : ∀ e a b, openClass e = openClass a → openClass e = openClass b →
    ((BipartiteIncidence.mk origin closedClass).without e).graph.Reachable
      (.inl (origin a)) (.inl (origin b))
  folded_labels : ∀ {a b}, label a = label b →
    (BipartiteIncidence.mk openClass closedClass).leftComponent (openClass a) =
      (BipartiteIncidence.mk openClass closedClass).leftComponent (openClass b)

namespace VertexBlock

variable {I E : Type} {w : Multiword I E} (B : VertexBlock w)

def vertexIncidence : BipartiteIncidence B.Vertex B.Closed B.Dart := ⟨B.origin,B.closedClass⟩
def edgeIncidence : BipartiteIncidence B.Open B.Closed B.Dart := ⟨B.openClass,B.closedClass⟩

def edgeComponent (d : B.Dart) : B.edgeIncidence.Component :=
  B.edgeIncidence.leftComponent (B.openClass d)

theorem edgeComponent_surjective : Function.Surjective B.edgeComponent :=
  (B.edgeIncidence.leftComponent_surjective B.closed_onto).comp B.open_onto

theorem vertex_tree : B.vertexIncidence.graph.IsTree :=
  ⟨B.vertex_connected, B.vertex_forest.acyclic⟩

instance finiteVertex : Finite B.Vertex := Finite.of_surjective _ B.site_onto

def flagsEquiv : Active B.phases ≃ B.phases × Bool where
  toFun f := (⟨f.val.1,f.property⟩,f.val.2)
  invFun f := ⟨(f.1.val,f.2),f.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finiteDart : Finite B.Dart := by
  let : Finite (Active B.phases) := Finite.of_injective B.flagsEquiv B.flagsEquiv.injective
  exact Finite.of_surjective _ B.owner_onto

instance finiteOpen : Finite B.Open := Finite.of_surjective _ B.open_onto
instance finiteClosed : Finite B.Closed := Finite.of_surjective _ B.closed_onto

theorem card_dart_le : Nat.card B.Dart ≤ 2 * B.phases.card := by
  let : Finite (Active B.phases) := Finite.of_injective B.flagsEquiv B.flagsEquiv.injective
  have bound := Nat.card_le_card_of_surjective _ B.owner_onto
  rw [Nat.card_congr B.flagsEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := B.phases), Fintype.card_coe, Nat.mul_comm] at bound
  exact bound

end VertexBlock
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.finiteDart
