import WellNestedWordProblem.RelativeSurfaceMaps.LocallyIrreducibleCores
import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient

/-! A single essential relative map has a locally irreducible
representative over the target words, with its own peripheral counts.
These counts need not be the same for different target words. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.SurfaceGraph.Spanning

section PhaseTracks

variable {I J A E : Type} [Fintype I] [Fintype J] {target : I → FreeGroup E}
variable {rim : J → FreeGroup A} {f : Hom target rim} {word : I → Word E}
variable {M : CoreModel f.hom.range} (T : PhaseTracks f word M)

theorem PhaseTracks.circuit_phase_count (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i)) (t : Tag word) :
    let G := T.circuitGraph reads live
    Nat.card {v : G.V // t ∈ G.used v} = total f.port f.degree t.1 := by
  classical
  let G := T.circuitGraph reads live
  let phaseVisit (q : PhaseTracks.Over (f := f) t.1) : {s : G.Visit // G.phase s = t} :=
    ⟨T.lift t q,T.phase_lift t q⟩
  have bijective : Function.Bijective phaseVisit := by
    constructor
    · intro q r same
      exact T.lift_vertex_injective reads live t (congrArg (fun s => T.vertex s.val) same)
    · intro s
      let v : T.Visit := s.val
      have atPhase : T.phase v = t := s.property
      have visited : ∃ q : PhaseTracks.Over (f := f) t.1, T.lift t q = v := by
        rw [← atPhase]
        exact T.recover_lift v
      obtain ⟨q,here⟩ := visited
      exact ⟨q,Subtype.ext here⟩
  let e := (Equiv.ofBijective phaseVisit bijective).trans (Projection.visitVertices G t)
  calc
    _ = Nat.card (PhaseTracks.Over (f := f) t.1) := Nat.card_congr e.symm
    _ = ∑ j : Ends f.port t.1, f.degree j.val := by
      rw [Nat.card_sigma]
      exact Finset.sum_congr rfl (fun j _ => Nat.card_fin (f.degree j.val))
    _ = _ := (sum_over f.port f.degree t.1).symm

end PhaseTracks

/-- An essential map with relatively indecomposable source of
rank at least two can be represented using the actual target turns.
All based loop maps are injective and each target turn has the count
specified by the original boundary degrees over its target word. -/
theorem Hom.realize_locallyIrreducible {I J A E : Type}
    [Fintype I] [Fintype J] [Fintype A] [Nontrivial A] [DecidableEq A] [Finite E] [DecidableEq E]
    {target : I → FreeGroup E} {rim : J → FreeGroup A} (f : Hom target rim)
    {word : I → Word E} (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (live : ∀ i, ¬ IsOfFinOrder (target i)) (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i))
    (nonempty : ∀ i, word i ≠ []) (irreducible : ¬ HasFreeSplitting (fun j => (rim j).toWord)) :
    ∃ H G : PeripheralGraph word, ∃ P : Projection H G,
      Folded G.src G.dst G.label ∧ (∀ u, Function.Injective (P.loopMap u)) ∧
      H.EdgesRead ∧ (∀ u, ∃ s, H.vertex s = u) ∧
      (∀ u, let L := H.localPiece u
        L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b) ∧
      (∀ t : Tag word, Nat.card {v : H.V // t ∈ H.used v} = total f.port f.degree t.1) ∧
      H.eulerDefect = (Nat.card A : ℤ) - 1 := by
  obtain ⟨M,loops,leafless,defect⟩ := leafless_core_with_prescribed_loops f word reads reduced nonempty
  let T := PhaseTracks.ofLoops f word M loops
  obtain ⟨H,P,chain,read,visited,links,count,actual⟩ :=
    T.unfold_locallyIrreducible reads live reduced nonempty irreducible leafless
  exact ⟨H,T.circuitGraph reads live,P,M.folded,fun u => (chain.loopMap_bijective u).injective,
    read,visited,links,fun t => (count t).trans (T.circuit_phase_count reads live t),actual.trans defect⟩

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.circuit_phase_count
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Hom.realize_locallyIrreducible
