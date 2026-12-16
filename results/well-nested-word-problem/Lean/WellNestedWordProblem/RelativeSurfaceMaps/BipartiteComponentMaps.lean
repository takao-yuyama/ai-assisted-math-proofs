import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

/-! Maps of incidence diagrams and the induced maps of their components. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

open SimpleGraph

variable {L R D L' R' D' : Type}
variable {B : BipartiteIncidence L R D} {B' : BipartiteIncidence L' R' D'}

/-- A map of both vertex types and the named physical edges. -/
structure Map (B : BipartiteIncidence L R D) (B' : BipartiteIncidence L' R' D') where
  left : L → L'
  right : R → R'
  edge : D → D'
  left_edge : ∀ d, left (B.left d) = B'.left (edge d)
  right_edge : ∀ d, right (B.right d) = B'.right (edge d)

namespace Map

variable (M : Map B B')

abbrev node : L ⊕ R → L' ⊕ R' := Sum.map M.left M.right

def hom : B.graph →g B'.graph where
  toFun := M.node
  map_rel' := by
    intro x y adj
    obtain ⟨_, d, ⟨h, k⟩ | ⟨h, k⟩⟩ := adj
    · have first : M.node x = Sum.inl (B'.left (M.edge d)) :=
        (congrArg M.node h).symm.trans (congrArg Sum.inl (M.left_edge d))
      have second : M.node y = Sum.inr (B'.right (M.edge d)) :=
        (congrArg M.node k).symm.trans (congrArg Sum.inr (M.right_edge d))
      change B'.graph.Adj (M.node x) (M.node y)
      rw [first, second]
      exact B'.edge_adj _
    · have first : M.node y = Sum.inl (B'.left (M.edge d)) :=
        (congrArg M.node h).symm.trans (congrArg Sum.inl (M.left_edge d))
      have second : M.node x = Sum.inr (B'.right (M.edge d)) :=
        (congrArg M.node k).symm.trans (congrArg Sum.inr (M.right_edge d))
      change B'.graph.Adj (M.node x) (M.node y)
      rw [first, second]
      exact (B'.edge_adj _).symm

def componentMap : B.Component → B'.Component := ConnectedComponent.map M.hom

@[simp] theorem component_left (l : L) :
    M.componentMap (B.leftComponent l) = B'.leftComponent (M.left l) := rfl

@[simp] theorem component_right (r : R) :
    M.componentMap (B.rightComponent r) = B'.rightComponent (M.right r) := rfl

theorem componentMap_surjective (leftOnto : Function.Surjective M.left)
    (rightOnto : Function.Surjective M.right) : Function.Surjective M.componentMap := by
  intro c
  refine c.ind ?_
  rintro (l | r)
  · obtain ⟨u, rfl⟩ := leftOnto l
    exact ⟨B.leftComponent u, rfl⟩
  · obtain ⟨u, rfl⟩ := rightOnto r
    exact ⟨B.rightComponent u, rfl⟩

private theorem same_node (leftConnected : ∀ {l m}, M.left l = M.left m →
      B.leftComponent l = B.leftComponent m)
    (rightConnected : ∀ {l m}, M.right l = M.right m →
      B.rightComponent l = B.rightComponent m) {u v : L ⊕ R} (h : M.node u = M.node v) :
    B.graph.Reachable u v := by
  cases u with
  | inl l =>
    cases v with
    | inl m => exact ConnectedComponent.exact (leftConnected (Sum.inl.inj h))
    | inr m => exact (Sum.inl_ne_inr h).elim
  | inr l =>
    cases v with
    | inl m => exact (Sum.inr_ne_inl h).elim
    | inr m => exact ConnectedComponent.exact (rightConnected (Sum.inr.inj h))

/-- Lift connectivity along one walk. Fibres only have to be connected
at nodes on the support of that walk. -/
theorem reachable_along (edgeOnto : Function.Surjective M.edge)
    {x y : L' ⊕ R'} (p : B'.graph.Walk x y)
    (fibres : ∀ n ∈ p.support, ∀ u v, M.node u = n → M.node v = n → B.graph.Reachable u v)
    {u v : L ⊕ R} (near : M.node u = x) (far : M.node v = y) : B.graph.Reachable u v := by
  induction p generalizing u v with
  | nil => exact fibres _ (by simp) _ _ near far
  | @cons x m y adj p ih =>
    have edges : ∃ d' : D',
        (Sum.inl (B'.left d') = x ∧ Sum.inr (B'.right d') = m) ∨
        (Sum.inl (B'.left d') = m ∧ Sum.inr (B'.right d') = x) := adj.2
    obtain ⟨d', orient⟩ := edges
    obtain ⟨d, rfl⟩ := edgeOnto d'
    let a : L ⊕ R := .inl (B.left d)
    let b : L ⊕ R := .inr (B.right d)
    have first : M.node a = Sum.inl (B'.left (M.edge d)) := congrArg Sum.inl (M.left_edge d)
    have second : M.node b = Sum.inr (B'.right (M.edge d)) := congrArg Sum.inr (M.right_edge d)
    have crossing : B.graph.Reachable a b := (B.edge_adj d).reachable
    have tail (n : L' ⊕ R') (inside : n ∈ p.support) :
        ∀ a b, M.node a = n → M.node b = n → B.graph.Reachable a b :=
      fibres _ (by simp [inside])
    rcases orient with ⟨one, two⟩ | ⟨one, two⟩
    · have start := fibres x (by simp) u a near (first.trans one)
      exact start.trans (crossing.trans (ih tail (second.trans two) far))
    · have start := fibres x (by simp) u b near (second.trans two)
      exact start.trans (crossing.symm.trans (ih tail (first.trans one) far))

/-- If vertex fibres lie in single components and physical edges lift,
connectivity of the images implies connectivity of the original nodes. -/
theorem reachable_of_map (edgeOnto : Function.Surjective M.edge)
    (leftConnected : ∀ {l m}, M.left l = M.left m → B.leftComponent l = B.leftComponent m)
    (rightConnected : ∀ {r s}, M.right r = M.right s → B.rightComponent r = B.rightComponent s)
    {u v : L ⊕ R} (connected : B'.graph.Reachable (M.node u) (M.node v)) :
    B.graph.Reachable u v := by
  obtain ⟨p⟩ := connected
  exact M.reachable_along edgeOnto p
    (fun _ _ _ _ one two => M.same_node leftConnected rightConnected (one.trans two.symm)) rfl rfl

theorem componentMap_injective (edgeOnto : Function.Surjective M.edge)
    (leftConnected : ∀ {l m}, M.left l = M.left m → B.leftComponent l = B.leftComponent m)
    (rightConnected : ∀ {r s}, M.right r = M.right s → B.rightComponent r = B.rightComponent s) :
    Function.Injective M.componentMap := by
  intro c d
  refine ConnectedComponent.ind₂ ?_ c d
  intro u v h
  exact ConnectedComponent.sound (M.reachable_of_map edgeOnto leftConnected rightConnected
    (ConnectedComponent.exact h))

theorem componentMap_bijective (leftOnto : Function.Surjective M.left)
    (rightOnto : Function.Surjective M.right) (edgeOnto : Function.Surjective M.edge)
    (leftConnected : ∀ {l m}, M.left l = M.left m → B.leftComponent l = B.leftComponent m)
    (rightConnected : ∀ {r s}, M.right r = M.right s → B.rightComponent r = B.rightComponent s) :
    Function.Bijective M.componentMap :=
  ⟨M.componentMap_injective edgeOnto leftConnected rightConnected,
    M.componentMap_surjective leftOnto rightOnto⟩

theorem map_physicalEdge (d : D) :
    Sym2.map M.node (B.physicalEdge d) = B'.physicalEdge (M.edge d) := by
  change s(Sum.inl (M.left (B.left d)), Sum.inr (M.right (B.right d))) = _
  rw [M.left_edge, M.right_edge]
  rfl

end Map
end WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.Map.componentMap_bijective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.Map.reachable_along
