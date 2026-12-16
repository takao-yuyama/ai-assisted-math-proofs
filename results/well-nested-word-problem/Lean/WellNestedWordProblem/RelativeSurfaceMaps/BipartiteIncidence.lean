import WNSurfaceGraphIndexedTrees
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Finite bipartite incidence diagrams with named physical edges. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

open SimpleGraph WellNestedWordProblem.SurfaceGraph.Spanning

/-- The two endpoints of each physical edge of a bipartite graph. -/
structure BipartiteIncidence (L R D : Type) where
  left : D → L
  right : D → R

namespace BipartiteIncidence

variable {L R D : Type} (B : BipartiteIncidence L R D)

def graph : SimpleGraph (L ⊕ R) := links (Sum.inl ∘ B.left) (Sum.inr ∘ B.right)

abbrev Component := B.graph.ConnectedComponent

def leftComponent (l : L) : B.Component := B.graph.connectedComponentMk (.inl l)

def rightComponent (r : R) : B.Component := B.graph.connectedComponentMk (.inr r)

theorem edge_adj (d : D) : B.graph.Adj (.inl (B.left d)) (.inr (B.right d)) :=
  ⟨Sum.inl_ne_inr, d, Or.inl ⟨rfl, rfl⟩⟩

theorem edge_component (d : D) : B.leftComponent (B.left d) = B.rightComponent (B.right d) :=
  ConnectedComponent.connectedComponentMk_eq_of_adj (B.edge_adj d)

theorem leftComponent_surjective (rightOnto : Function.Surjective B.right) :
    Function.Surjective B.leftComponent := by
  intro c
  refine c.ind ?_
  rintro (l | r)
  · exact ⟨l, rfl⟩
  · obtain ⟨d, rfl⟩ := rightOnto r
    exact ⟨B.left d, B.edge_component d⟩

/-- Remove a single physical edge and retain the vertices on both sides. -/
def without (d : D) : BipartiteIncidence L R {a : D // a ≠ d} :=
  ⟨B.left ∘ Subtype.val, B.right ∘ Subtype.val⟩

theorem without_le (d : D) : (B.without d).graph ≤ B.graph := by
  intro x y h
  obtain ⟨ne, a, orient⟩ := h
  exact ⟨ne, a.val, orient⟩

/-- A quantity defined on both sides descends if every physical edge
has equal values at its two ends. -/
def descend {X : Type} (l : L → X) (r : R → X)
    (glue : ∀ d, l (B.left d) = r (B.right d)) : B.Component → X :=
  ConnectedComponent.lift (Sum.elim l r) fun _ _ walk simple => by
    induction walk with
    | nil => rfl
    | @cons v u z edge walk ih =>
      refine Eq.trans ?_ (ih simple.of_cons)
      obtain ⟨_, d, ⟨one, two⟩ | ⟨one, two⟩⟩ := edge
      · exact (congrArg (Sum.elim l r) one).symm.trans
          ((glue d).trans (congrArg (Sum.elim l r) two))
      · exact (congrArg (Sum.elim l r) two).symm.trans
          ((glue d).symm.trans (congrArg (Sum.elim l r) one))

@[simp] theorem descend_left {X : Type} (l : L → X) (r : R → X)
    (glue : ∀ d, l (B.left d) = r (B.right d)) (x : L) :
    B.descend l r glue (B.leftComponent x) = l x := rfl

@[simp] theorem descend_right {X : Type} (l : L → X) (r : R → X)
    (glue : ∀ d, l (B.left d) = r (B.right d)) (x : R) :
    B.descend l r glue (B.rightComponent x) = r x := rfl

/-- A forest of physical edges. The second field detects the two-edge
cycles that would vanish in the underlying simple graph. -/
structure IsForest : Prop where
  acyclic : B.graph.IsAcyclic
  uniqueEdge : Function.Injective (fun d => (B.left d, B.right d))

def physicalEdge (d : D) : Sym2 (L ⊕ R) := s(.inl (B.left d), .inr (B.right d))

theorem physicalEdge_injective (forest : B.IsForest) : Function.Injective B.physicalEdge := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨left, right⟩ | ⟨left, _⟩
  · exact forest.uniqueEdge (Prod.ext (Sum.inl.inj left) (Sum.inr.inj right))
  · exact (Sum.inl_ne_inr left).elim

theorem physicalEdge_notMem_without (forest : B.IsForest) (d : D) :
    B.physicalEdge d ∉ (B.without d).graph.edgeSet := by
  intro h
  have adjacent := (B.without d).graph.mem_edgeSet.mp h
  rcases adjacent with ⟨_, a, ⟨one, two⟩ | ⟨one, _⟩⟩
  · exact a.property (forest.uniqueEdge (Prod.ext (Sum.inl.inj one) (Sum.inr.inj two)))
  · exact Sum.inl_ne_inr one

private abbrev Fibre (c : B.Component) := {d : D // B.leftComponent (B.left d) = c}

private def leftEnd (c : B.Component) (d : B.Fibre c) : c :=
  ⟨.inl (B.left d.val), d.property⟩

private def rightEnd (c : B.Component) (d : B.Fibre c) : c :=
  ⟨.inr (B.right d.val), (B.edge_component d.val).symm.trans d.property⟩

private def componentEdge (c : B.Component) (d : B.Fibre c) : c.toSimpleGraph.edgeSet :=
  ⟨s(B.leftEnd c d, B.rightEnd c d), c.toSimpleGraph.mem_edgeSet.mpr (B.edge_adj d.val)⟩

private theorem componentEdge_injective (forest : B.IsForest) (c : B.Component) :
    Function.Injective (B.componentEdge c) := by
  intro a b eq
  have ends := congrArg (fun s : c.toSimpleGraph.edgeSet => s.val) eq
  rcases Sym2.eq_iff.mp ends with ⟨one, two⟩ | ⟨one, _⟩
  · apply Subtype.ext
    apply forest.uniqueEdge
    exact Prod.ext (Sum.inl.inj (congrArg Subtype.val one))
      (Sum.inr.inj (congrArg Subtype.val two))
  · have impossible : (Sum.inl (B.left a.val) : L ⊕ R) = Sum.inr (B.right b.val) :=
      congrArg Subtype.val one
    exact (Sum.inl_ne_inr impossible).elim

private theorem componentEdge_surjective (c : B.Component) :
    Function.Surjective (B.componentEdge c) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hv : B.graph.Adj u.val v.val := c.toSimpleGraph.mem_edgeSet.mp he
    obtain ⟨_, d, ⟨one, two⟩ | ⟨one, two⟩⟩ := hv
    · let a : B.Fibre c := ⟨d, (congrArg B.graph.connectedComponentMk one).trans u.property⟩
      have al : B.leftEnd c a = u := Subtype.ext one
      have ar : B.rightEnd c a = v := Subtype.ext two
      exact ⟨a, Subtype.ext (by change s(B.leftEnd c a, B.rightEnd c a) = s(u,v); rw [al, ar])⟩
    · let a : B.Fibre c := ⟨d, (congrArg B.graph.connectedComponentMk one).trans v.property⟩
      have al : B.leftEnd c a = v := Subtype.ext one
      have ar : B.rightEnd c a = u := Subtype.ext two
      exact ⟨a, Subtype.ext (by
        change s(B.leftEnd c a, B.rightEnd c a) = s(u,v)
        rw [al, ar]
        exact Sym2.eq_swap)⟩

private noncomputable def componentEdges (forest : B.IsForest) (c : B.Component) :
    B.Fibre c ≃ c.toSimpleGraph.edgeSet :=
  Equiv.ofBijective (B.componentEdge c)
    ⟨B.componentEdge_injective forest c, B.componentEdge_surjective c⟩

private theorem card_edges_by_component [Finite D] [Fintype B.Component] :
    Nat.card D = ∑ c : B.Component, Nat.card (B.Fibre c) :=
  (Nat.card_congr (Equiv.sigmaFiberEquiv (B.leftComponent ∘ B.left)).symm).trans Nat.card_sigma

private theorem card_vertices_by_component [Finite L] [Finite R] [Fintype B.Component] :
    Nat.card (L ⊕ R) = ∑ c : B.Component, Nat.card c := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  exact (Nat.card_congr (Equiv.sigmaFiberEquiv B.graph.connectedComponentMk).symm).trans Nat.card_sigma

/-- Euler's formula for an incidence forest, counting its physical edges. -/
theorem card_components_add_edges [Finite L] [Finite R] [Finite D] (forest : B.IsForest) :
    Nat.card B.Component + Nat.card D = Nat.card L + Nat.card R := by
  classical
  let := Fintype.ofFinite B.Component
  have part (c : B.Component) : 1 + Nat.card (B.Fibre c) = Nat.card c := by
    have tree : c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph, forest.acyclic.induce c.supp⟩
    rw [Nat.card_congr (B.componentEdges forest c), Nat.add_comm]
    exact SimpleGraph.isTree_iff_connected_and_card.mp tree |>.2
  rw [B.card_edges_by_component, ← Nat.card_sum, B.card_vertices_by_component]
  simp_rw [← part, Finset.sum_add_distrib]
  simp [Nat.card_eq_fintype_card]

/-- The equality in the component count characterizes forests of
physical edges, including the absence of parallel edges. -/
theorem isForest_of_card_components_add_edges [Finite L] [Finite R] [Finite D]
    (count : Nat.card B.Component + Nat.card D = Nat.card L + Nat.card R) : B.IsForest := by
  classical
  let := Fintype.ofFinite B.Component
  have bound (c : B.Component) : Nat.card c ≤ Nat.card (B.Fibre c) + 1 :=
    c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one.trans
      (Nat.add_le_add_right (Nat.card_le_card_of_surjective _ (B.componentEdge_surjective c)) 1)
  have sumEq : (∑ c : B.Component, Nat.card c) = ∑ c : B.Component, (Nat.card (B.Fibre c) + 1) := by
    rw [← B.card_vertices_by_component, Finset.sum_add_distrib, ← B.card_edges_by_component]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    rw [Nat.card_sum, add_comm (Nat.card D)]
    exact count.symm
  have full (c : B.Component) : Nat.card c = Nat.card (B.Fibre c) + 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun c _ => bound c)).mp sumEq c (Finset.mem_univ c)
  have exactEdges (c : B.Component) : Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c := by
    apply le_antisymm _ c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [full c]
    exact Nat.add_le_add_right (Nat.card_le_card_of_surjective _ (B.componentEdge_surjective c)) 1
  have tree (c : B.Component) : c.toSimpleGraph.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph, exactEdges c⟩
  have injective (c : B.Component) : Function.Injective (B.componentEdge c) :=
    ((B.componentEdge_surjective c).bijective_of_nat_card_le (by
      have h₁ := exactEdges c
      have h₂ := full c
      omega)).injective
  refine ⟨?_, ?_⟩
  · intro u cycle cyclic
    let c := B.graph.connectedComponentMk u
    have inside (v : L ⊕ R) (hv : v ∈ cycle.support) : v ∈ c.supp :=
      (ConnectedComponent.mem_supp_iff c v).mpr
        (ConnectedComponent.sound (cycle.takeUntil v hv).reachable).symm
    let q := cycle.induce c.supp inside
    have cyc : q.IsCycle := by
      apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce c.supp).toHom)
      change @Walk.IsCycle _ B.graph u
        ((cycle.induce c.supp inside).map (SimpleGraph.Embedding.induce c.supp).toHom)
      rw [Walk.map_induce]
      exact cyclic
    exact (tree c).isAcyclic q cyc
  · intro a b eq
    have one : B.left a = B.left b := congrArg Prod.fst eq
    have two : B.right a = B.right b := congrArg Prod.snd eq
    let c := B.leftComponent (B.left a)
    let da : B.Fibre c := ⟨a, rfl⟩
    let db : B.Fibre c := ⟨b, congrArg B.leftComponent one.symm⟩
    have near : B.leftEnd c da = B.leftEnd c db := Subtype.ext (congrArg Sum.inl one)
    have far : B.rightEnd c da = B.rightEnd c db := Subtype.ext (congrArg Sum.inr two)
    have same : B.componentEdge c da = B.componentEdge c db := by
      apply Subtype.ext
      change s(B.leftEnd c da, B.rightEnd c da) = s(B.leftEnd c db, B.rightEnd c db)
      rw [near, far]
    exact congrArg Subtype.val (injective c same)

end BipartiteIncidence
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.descend
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.card_components_add_edges
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.isForest_of_card_components_add_edges
