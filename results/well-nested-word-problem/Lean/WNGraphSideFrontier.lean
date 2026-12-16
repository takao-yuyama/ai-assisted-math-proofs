import WNGraphFiniteCutReplacement

/-! Infinite components of an induced side in a one-ended graph must meet
infinitely many vertices adjacent to the other side. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {V : Type} {D : SimpleGraph V}

/-- In a one-ended graph, an infinite component of an induced side beyond a
finite obstacle still meets infinitely many vertices of the side's frontier,
provided the other side is infinite. -/
theorem infinite_frontier_of_side_component [D.LocallyFinite]
    (connected : D.Preconnected) (oneEnd : Subsingleton D.end)
    {S : Set V} (other : Sᶜ.Infinite) {B : Finset S}
    (C : (D.induce S).ComponentCompl B) (infinite : C.supp.Infinite) :
    ((Subtype.val '' C.supp) ∩ frontier D S).Infinite := by
  classical
  let M : Set V := Subtype.val '' C.supp
  have within : M ⊆ S := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  change (M ∩ frontier D S).Infinite
  by_contra frontierFinite
  let F : Set V := (M ∩ frontier D S) ∪ (Subtype.val '' (B : Set S))
  have finiteF : F.Finite := (not_infinite.mp frontierFinite).union (B.finite_toSet.image _)
  have near (u v : V) (adj : D.Adj u v) (hu : u ∈ M) (hv : v ∉ M) :
      u ∈ closedNeighborhood D F ∧ v ∈ closedNeighborhood D F := by
    by_cases vs : v ∈ S
    · obtain ⟨u', hu', rfl⟩ := hu
      let v' : S := ⟨v, vs⟩
      have deleted : v' ∈ B := by
        by_contra outside
        have inside : v' ∈ C.supp := ComponentCompl.mem_of_adj u' v' hu' outside adj
        exact hv ⟨v', inside, rfl⟩
      have inF : v ∈ F := Or.inr ⟨v', deleted, rfl⟩
      exact ⟨mem_closedNeighborhood_of_adj inF adj.symm, mem_closedNeighborhood_of_mem inF⟩
    · have edge : u ∈ frontier D S := ⟨v, adj, fun eq => vs (eq.mp (within hu))⟩
      have inF : u ∈ F := Or.inl ⟨hu, edge⟩
      exact ⟨mem_closedNeighborhood_of_mem inF, mem_closedNeighborhood_of_adj inF adj⟩
  have finiteBoundary : (frontier D M).Finite := (closedNeighborhood_finite finiteF).subset (by
    rintro u ⟨v, adj, across⟩
    by_cases hu : u ∈ M
    · have hv : v ∉ M := fun hv => across ⟨fun _ => hv, fun _ => hu⟩
      exact (near u v adj hu hv).1
    · have hv : v ∈ M := Classical.byContradiction (fun hv => across ⟨fun h => (hu h).elim,
        fun h => (hv h).elim⟩)
      exact (near v u adj.symm hv hu).2)
  have cut : FiniteCut D M :=
    ⟨infinite.image Subtype.val_injective.injOn, other.mono (compl_subset_compl.mpr within),
      finiteBoundary⟩
  obtain ⟨a, b, distinct⟩ := (nontrivial_end_of_finite_cut connected cut).exists_pair_ne
  exact distinct (oneEnd.elim a b)

end WellNestedWordProblem.GraphEnds
