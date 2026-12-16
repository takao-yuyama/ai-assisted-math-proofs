import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteComponentMaps

/-! Removing named edges and mapping paths that avoid their preimages. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

open SimpleGraph

variable {L R D : Type} (B : BipartiteIncidence L R D)

theorem physicalEdge_mem (d : D) : B.physicalEdge d ∈ B.graph.edgeSet :=
  B.graph.mem_edgeSet.mpr (B.edge_adj d)

theorem exists_physicalEdge {e : Sym2 (L ⊕ R)} (mem : e ∈ B.graph.edgeSet) :
    ∃ d, B.physicalEdge d = e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨_, d, ⟨one, two⟩ | ⟨one, two⟩⟩ := B.graph.mem_edgeSet.mp mem
    · exact ⟨d, congrArg₂ (fun x y => s(x,y)) one two⟩
    · exact ⟨d, (congrArg₂ (fun x y => s(x,y)) one two).trans Sym2.eq_swap⟩

theorem physicalEdge_mem_without {d e : D} (different : d ≠ e) :
    B.physicalEdge d ∈ (B.without e).graph.edgeSet :=
  (B.without e).physicalEdge_mem ⟨d, different⟩

theorem without_eq_deleteEdges (forest : B.IsForest) (d : D) :
    (B.without d).graph = B.graph.deleteEdges {B.physicalEdge d} := by
  apply SimpleGraph.edgeSet_injective
  rw [SimpleGraph.edgeSet_deleteEdges]
  ext e
  constructor
  · intro h
    refine ⟨SimpleGraph.edgeSet_mono (B.without_le d) h, ?_⟩
    rintro rfl
    exact B.physicalEdge_notMem_without forest d h
  · rintro ⟨h, missing⟩
    obtain ⟨a, rfl⟩ := B.exists_physicalEdge h
    exact B.physicalEdge_mem_without (fun eq =>
      missing (Set.mem_singleton_iff.mpr (congrArg B.physicalEdge eq)))

/-- In an incidence forest a physical edge is a bridge. -/
theorem separated_without (forest : B.IsForest) (d : D) :
    ¬ (B.without d).graph.Reachable (.inl (B.left d)) (.inr (B.right d)) := by
  rw [B.without_eq_deleteEdges forest d]
  exact SimpleGraph.isAcyclic_iff_forall_isBridge.mp forest.acyclic (B.physicalEdge_mem d)

namespace Map

variable {B} {L' R' D' : Type} {B' : BipartiteIncidence L' R' D'} (M : Map B B')

/-- A walk avoiding all preimages of a physical edge maps to a
walk after that physical edge is deleted. -/
theorem reachable_without (forest : B'.IsForest) (e : D') {x y : L ⊕ R}
    (walk : B.graph.Walk x y)
    (avoid : ∀ d, M.edge d = e → B.physicalEdge d ∉ walk.edges) :
    (B'.without e).graph.Reachable (M.node x) (M.node y) := by
  classical
  let image := walk.map M.hom
  have misses : ∀ z ∈ image.edges, z ∉ ({B'.physicalEdge e} : Set _) := by
    intro z mem bad
    change z ∈ (walk.map M.hom).edges at mem
    rw [Walk.edges_map] at mem
    obtain ⟨f, used, moved⟩ := List.mem_map.mp mem
    obtain ⟨d, rfl⟩ := B.exists_physicalEdge (walk.edges_subset_edgeSet used)
    have badEdge : B'.physicalEdge (M.edge d) = B'.physicalEdge e :=
      (M.map_physicalEdge d).symm.trans (moved.trans (Set.mem_singleton_iff.mp bad))
    exact avoid d (B'.physicalEdge_injective forest badEdge) used
  rw [B'.without_eq_deleteEdges forest e]
  exact (image.toDeleteEdges _ misses).reachable

end Map
end WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.without_eq_deleteEdges
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.Map.reachable_without
