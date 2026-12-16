import WellNestedWordProblem.RelativeSurfaceMaps.IndexedWhiteheadLinks
import WellNestedWordProblem.RelativeSurfaceMaps.IndexedLoopGroups
import WellNestedWordProblem.RelativeSurfaceMaps.BlockMaximum

/-! Actual graph sources, whose peripheral counts may vary by target
word, can be assembled whenever the total count is constant. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E K : Type} [Fintype K] {w : Multiword I E}
variable (H : K → PeripheralGraph w)

theorem indexed_folded (folded : ∀ k, Folded (H k).src (H k).dst (H k).label) :
    Folded (indexed H).src (indexed H).dst (indexed H).label := by
  constructor
  · rintro ⟨k,e⟩ ⟨j,f⟩ label site
    have union : (⟨k,(H k).src e⟩ : Σ k, (H k).V) = ⟨j,(H j).src f⟩ := site
    have same : k = j := congrArg Sigma.fst union
    subst j
    exact congrArg (Sigma.mk k) ((folded k).outgoing e f label (Sigma.mk.inj_iff.mp union).2.eq)
  · rintro ⟨k,e⟩ ⟨j,f⟩ label site
    have union : (⟨k,(H k).dst e⟩ : Σ k, (H k).V) = ⟨j,(H j).dst f⟩ := site
    have same : k = j := congrArg Sigma.fst union
    subst j
    exact congrArg (Sigma.mk k) ((folded k).incoming e f label (Sigma.mk.inj_iff.mp union).2.eq)

variable [Fintype I]

theorem indexed_phase_count (t : Tag w) :
    Nat.card {v : (indexed H).V // t ∈ (indexed H).used v} =
      ∑ k, Nat.card {u : (H k).V // t ∈ (H k).used u} := by
  let e : {v : (indexed H).V // t ∈ (indexed H).used v} ≃
      Σ k, {u : (H k).V // t ∈ (H k).used u} :=
    { toFun := fun ⟨⟨k,u⟩,h⟩ => ⟨k,⟨u,(indexed_used H k u).symm ▸ h⟩⟩
      invFun := fun ⟨k,⟨u,h⟩⟩ => ⟨⟨k,u⟩,indexed_used H k u ▸ h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_sigma

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open scoped BigOperators

variable {I E K : Type} [Fintype I] [Fintype K] {w : Multiword I E}
variable {H G : K → PeripheralGraph w} (P : ∀ k, Projection (H k) (G k))

/-- Assemble a family of marked sources with a common total
peripheral degree. Individual sources need no degree balance. -/
theorem exists_competitor_of_projected_components
    (folded : ∀ k, Folded (G k).src (G k).dst (G k).label)
    (injective : ∀ k u, Function.Injective ((P k).loopMap u))
    (read : ∀ k, (H k).EdgesRead)
    (visited : ∀ k u, ∃ s, (H k).vertex s = u)
    (links : ∀ k u, let L := (H k).localPiece u
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b)
    (n : ℕ) (positive : 0 < n)
    (uniform : ∀ t : Tag w, (∑ k, Nat.card {u : (H k).V // t ∈ (H k).used u}) = n) :
    ∃ C : Competitor w, C.degree = n ∧ C.graph.eulerDefect = ∑ k, (H k).eulerDefect := by
  let Q := Projection.indexed P
  obtain ⟨C,graph,degree⟩ := exists_competitor_of_projection Q
    (Projection.indexed_loopMap_injective P injective) (indexed_folded G folded)
    (indexed_edgesRead H read) (indexed_vertices_visited H visited) (indexed_links H links)
    n positive (fun t => (indexed_phase_count H t).trans (uniform t))
  exact ⟨C,degree,(congrArg PeripheralGraph.eulerDefect graph).trans (indexed_eulerDefect H)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexed_folded
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexed_phase_count
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.exists_competitor_of_projected_components
