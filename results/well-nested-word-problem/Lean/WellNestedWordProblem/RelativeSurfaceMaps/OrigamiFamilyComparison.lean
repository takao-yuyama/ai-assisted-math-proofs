import WellNestedWordProblem.RelativeSurfaceMaps.LocallyIrreducibleCores
import WellNestedWordProblem.RelativeSurfaceMaps.IndexedWhiteheadLinks
import WellNestedWordProblem.RelativeSurfaceMaps.IndexedLoopGroups
import WellNestedWordProblem.RelativeSurfaceMaps.BlockMaximum

/-! Realize an algebraic family of relatively indecomposable free
pairs in the class over which the essential-origami maximum is taken. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon
open scoped BigOperators

variable {I E : Type} [Fintype I] [Finite E] [DecidableEq E]
variable {target : I → FreeGroup E} (S : FreePairFamily target) {word : I → Word E}

/-- Use the actual peripheral markings in every core. Their unfolded
union has the prescribed degree and Euler defect, and its projection
onto the folded union is injective on every based loop group. -/
theorem realize_origami_competitor
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ []) :
    ∃ C : Competitor word, C.degree = S.sheets ∧ C.graph.eulerDefect = S.defect := by
  classical
  obtain ⟨M,loops,leafless,χ⟩ := S.prescribed_cores word reads reduced nonempty
  let T (p : S.Parts) := PhaseTracks.ofLoops (S.map p) word (M p) (loops p)
  let G (p : S.Parts) := (T p).circuitGraph reads live
  have localSource (p : S.Parts) : ∃ H : PeripheralGraph word, ∃ P : Projection H (G p),
      Unfolding P ∧ H.EdgesRead ∧ (∀ u, ∃ s, H.vertex s = u) ∧
      (∀ u, let L := H.localPiece u
        L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b) ∧
      H.eulerDefect = (Nat.card (M p).E : ℤ) - Nat.card (M p).V := by
    let _ := S.nontrivialAlphabet p
    obtain ⟨H,P,chain,read,visited,links,_,actual⟩ :=
      (T p).unfold_locallyIrreducible reads live reduced nonempty (S.irreducible p) (leafless p)
    exact ⟨H,P,chain,read,visited,links,actual⟩
  choose H P chain read visited links defect using localSource
  let Q : Projection (indexed H) (markedGraph T reads live) := Projection.indexed P
  have injective (u : (indexed H).V) : Function.Injective (Q.loopMap u) :=
    Projection.indexed_loopMap_injective P (fun p v => ((chain p).loopMap_bijective v).injective) u
  have degree (t : Tag word) :
      Nat.card {v : (indexed H).V // t ∈ (indexed H).used v} = S.sheets :=
    (Q.phase_count t).trans (marked_count T reads live t)
  obtain ⟨C,graph,sheets⟩ := exists_competitor_of_projection Q injective (marked_folded T reads live)
    (indexed_edgesRead H read) (indexed_vertices_visited H visited) (indexed_links H links)
    S.sheets S.positive degree
  refine ⟨C,sheets,?_⟩
  rw [graph,indexed_eulerDefect H,← χ]
  exact Finset.sum_congr rfl (fun p _ => defect p)

/-- The actual essential-origami maximum bounds an algebraic
competitor's Euler defect per sheet. -/
theorem compare_origami_maximum (maximum : Competitor word)
    (maximal : ∀ C : Competitor word, (C.graph.eulerDefect : ℚ) / C.degree ≤
      (maximum.graph.eulerDefect : ℚ) / maximum.degree)
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ []) :
    (S.defect : ℚ) / S.sheets ≤ (maximum.graph.eulerDefect : ℚ) / maximum.degree := by
  obtain ⟨C,degree,defect⟩ := S.realize_origami_competitor reads live reduced nonempty
  simpa only [degree,defect] using maximal C

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.realize_origami_competitor
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.compare_origami_maximum
