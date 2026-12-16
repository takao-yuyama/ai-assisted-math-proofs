import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldCut

/-! Repeated unfolding removes the cut vertices in the individual
Whitehead components. The number of visits is fixed, and the number
of edges, all of which are traversed, strictly increases. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon

variable {I E : Type} {w : Multiword I E}

/-- The projection is obtained by a finite sequence of the actual
one-edge unfoldings. -/
inductive Unfolding : {H G : PeripheralGraph w} → Projection H G → Prop
  | refl (G : PeripheralGraph w) : Unfolding (Projection.id G)
  | step {H G : PeripheralGraph w} {a : Lit G.E'} (C : TurnPartition G a)
      {P : Projection H C.graph} : Unfolding P → Unfolding (P.trans C.projection)

variable [Fintype I]

instance finiteVisits (G : PeripheralGraph w) : Finite G.Visit :=
  Finite.of_injective (fun s => (G.vertex s,G.phase s)) (fun _ _ eq =>
    G.separated (congrArg Prod.fst eq) (congrArg Prod.snd eq))

theorem edge_bound (G : PeripheralGraph w) (read : G.EdgesRead) :
    Nat.card G.E' ≤ Nat.card G.Visit :=
  Nat.card_le_card_of_surjective (fun s => (G.dart s).1) read

private theorem unfold_with_budget (n : ℕ) (G : PeripheralGraph w) (read : G.EdgesRead)
    (budget : Nat.card G.Visit - Nat.card G.E' = n) :
    ∃ H : PeripheralGraph w, ∃ P : Projection H G, Unfolding P ∧ H.EdgesRead ∧
      (∀ v, (H.localPiece v).DeletionConnected) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card G.E' : ℤ) - Nat.card G.V := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n smaller =>
    classical
    by_cases done : ∀ v, (G.localPiece v).DeletionConnected
    · exact ⟨G, Projection.id G, .refl G, read, done, rfl⟩
    · obtain ⟨v,failed⟩ := not_forall.mp done
      obtain ⟨q,⟨cut⟩⟩ := (G.localPiece v).exists_cut failed
      let C := TurnPartition.ofCut cut
      have read' : C.graph.EdgesRead := TurnPartition.ofCut_reads cut read
      have visits : Nat.card C.graph.Visit = Nat.card G.Visit := rfl
      have enough := C.graph.edge_bound read'
      have next_budget : Nat.card C.graph.Visit - Nat.card C.graph.E' < n := by
        rw [C.graph_edge_card, visits] at enough ⊢
        omega
      obtain ⟨H,P,chain,root_read,finished,χ⟩ := smaller _ next_budget C.graph read' rfl
      exact ⟨H, P.trans C.projection, .step C chain, root_read, finished, χ.trans C.graph_defect⟩

/-- A finite sequence of the graph moves makes deletion connected in
every Whitehead component without changing the Euler defect. -/
theorem unfold_to_deletion_connected (G : PeripheralGraph w) (read : G.EdgesRead) :
    ∃ H : PeripheralGraph w, ∃ P : Projection H G, Unfolding P ∧ H.EdgesRead ∧
      (∀ v, (H.localPiece v).DeletionConnected) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card G.E' : ℤ) - Nat.card G.V :=
  unfold_with_budget _ G read rfl

/-- Also record the transfer of the degree at every target turn. -/
theorem unfold_with_phase_counts (G : PeripheralGraph w) (read : G.EdgesRead) :
    ∃ H : PeripheralGraph w, ∃ P : Projection H G, Unfolding P ∧ H.EdgesRead ∧
      (∀ v, (H.localPiece v).DeletionConnected) ∧
      (∀ t : Tag w, Nat.card {v : H.V // t ∈ H.used v} = Nat.card {v : G.V // t ∈ G.used v}) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card G.E' : ℤ) - Nat.card G.V := by
  obtain ⟨H,P,chain,used,done,χ⟩ := G.unfold_to_deletion_connected read
  exact ⟨H,P,chain,used,done,P.phase_count,χ⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.unfold_to_deletion_connected
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.unfold_with_phase_counts
