import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldCut

/-! Disjoint unions of marked graphs, with the original component
retained at every vertex, edge and peripheral turn. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E K : Type} {w : Multiword I E}
variable (H : K → PeripheralGraph w)

abbrev indexedSource (e : Σ k, (H k).E') : Σ k, (H k).V :=
  ⟨e.1,(H e.1).src e.2⟩

abbrev indexedTarget (e : Σ k, (H k).E') : Σ k, (H k).V :=
  ⟨e.1,(H e.1).dst e.2⟩

def indexedDart (k : K) (d : Lit (H k).E') : Lit (Σ k, (H k).E') :=
  (⟨k,d.1⟩,d.2)

theorem indexed_initial (k : K) (d : Lit (H k).E') :
    initialEnd (indexedSource H) (indexedTarget H) (indexedDart H k d) =
      ⟨k,initialEnd (H k).src (H k).dst d⟩ := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

variable [Finite K]

/-- Assemble a finite family without identifying any cells. -/
def indexed : PeripheralGraph w where
  V := Σ k, (H k).V
  E' := Σ k, (H k).E'
  Visit := Σ k, (H k).Visit
  finiteV := inferInstance
  finiteE := inferInstance
  src := indexedSource H
  dst := indexedTarget H
  label := fun e => (H e.1).label e.2
  next := Equiv.sigmaCongrRight (fun k => (H k).next)
  dart := fun s => indexedDart H s.1 ((H s.1).dart s.2)
  phase := fun s => (H s.1).phase s.2
  step := by
    rintro ⟨k,s⟩
    change initialEnd (indexedSource H) (indexedTarget H) (indexedDart H k (flip ((H k).dart s))) =
      initialEnd (indexedSource H) (indexedTarget H) (indexedDart H k ((H k).dart ((H k).next s)))
    rw [indexed_initial, indexed_initial, (H k).step s]
  phase_next := fun s => (H s.1).phase_next s.2
  dart_label := fun s => (H s.1).dart_label s.2
  separated := by
    rintro ⟨k,s⟩ ⟨j,t⟩ loc phase
    change initialEnd (indexedSource H) (indexedTarget H) (indexedDart H k ((H k).dart s)) =
      initialEnd (indexedSource H) (indexedTarget H) (indexedDart H j ((H j).dart t)) at loc
    rw [indexed_initial, indexed_initial] at loc
    have equal : k = j := congrArg Sigma.fst loc
    subst j
    exact congrArg (Sigma.mk k) ((H k).separated (Sigma.mk.inj_iff.mp loc).2.eq phase)

theorem indexed_vertex (k : K) (s : (H k).Visit) :
    (indexed H).vertex ⟨k,s⟩ = ⟨k,(H k).vertex s⟩ :=
  indexed_initial H k _

theorem indexed_flag (k : K) (f : Flag (H k).Visit) :
    (indexed H).flagDart (⟨k,f.1⟩,f.2) = indexedDart H k ((H k).flagDart f) := by
  rcases f with ⟨s,b⟩
  cases b <;> rfl

theorem indexed_edgesRead (read : ∀ k, (H k).EdgesRead) : (indexed H).EdgesRead := by
  rintro ⟨k,e⟩
  obtain ⟨s,at_⟩ := read k e
  exact ⟨⟨k,s⟩,congrArg (Sigma.mk k) at_⟩

theorem indexed_vertices_visited (visited : ∀ k u, ∃ s, (H k).vertex s = u) :
    ∀ u, ∃ s, (indexed H).vertex s = u := by
  rintro ⟨k,u⟩
  obtain ⟨s,at_⟩ := visited k u
  exact ⟨⟨k,s⟩,(indexed_vertex H k s).trans (congrArg (Sigma.mk k) at_)⟩

theorem indexed_eulerDefect [Fintype K] :
    (indexed H).eulerDefect = ∑ k, (H k).eulerDefect := by
  change (Nat.card (Σ k, (H k).E') : ℤ) - Nat.card (Σ k, (H k).V) =
    ∑ k, ((Nat.card (H k).E' : ℤ) - Nat.card (H k).V)
  rw [Nat.card_sigma, Nat.card_sigma, Finset.sum_sub_distrib]
  push_cast
  rfl

namespace Projection

variable {H} {G : K → PeripheralGraph w}

/-- Combine projections with no changes to their component indices. -/
def indexed (P : ∀ k, Projection (H k) (G k)) :
    Projection (PeripheralGraph.indexed H) (PeripheralGraph.indexed G) where
  vertexMap v := ⟨v.1,(P v.1).vertexMap v.2⟩
  edgeMap e := ⟨e.1,(P e.1).edgeMap e.2⟩
  visitMap := Equiv.sigmaCongrRight (fun k => (P k).visitMap)
  source e := congrArg (Sigma.mk e.1) ((P e.1).source e.2)
  target e := congrArg (Sigma.mk e.1) ((P e.1).target e.2)
  label e := (P e.1).label e.2
  next s := congrArg (Sigma.mk s.1) ((P s.1).next s.2)
  dart s := congrArg (indexedDart G s.1) ((P s.1).dart s.2)
  phase s := (P s.1).phase s.2

end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexed
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexed_eulerDefect
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.indexed
