import WellNestedWordProblem.AnnulusSplitting.ShortestAxes
import WellNestedWordProblem.AnnulusSplitting.SurfaceMinimumInput
import WellNestedWordProblem.AnnulusSplitting.TranslateNormalization

/-! The global minimum among essential patterns can be taken to be a
locally shortest axis with the same minimum bounds. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology

variable {G T : Type} [Group G] {ev : T → G}

set_option maxHeartbeats 3400000 in
/-- Choose a shortest cyclic axis whose period weight and length
minimize over essential patterns in every separating cyclic cover. -/
theorem exists_four_point_surface_type_global_shortest_axis
    (m : Marking ev) (one : OneEnded ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ b : G, Function.Injective (fun j : ℤ => b ^ j) → ¬ ThreeRelativeEnds m b)
    {a₀ : G} (live₀ : Function.Injective (fun j : ℤ => a₀ ^ j))
    (ends₀ : Nontrivial (Schreier.graph m a₀).end) :
    ∃ (rank : ℕ) (eval : Fin rank → G) (words : List (List (Fin rank × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let v := markedVoltage eval words valid
      Function.Surjective (FreeGroup.lift eval) ∧ SimplyConnectedSpace (RegularCover v) ∧
      ∃ (a : G) (_ : AxisPoles m a) (A : LocallyShortestAxis v a) (cut : ShortestCut v a A.shore),
        let weight := (crossingEdges (liftedGraph v a) A.shore).ncard
        Nontrivial (Schreier.graph m a).end ∧ A.positions = cut.positions ∘ projectRegularCutEdge v a ∧
        ∀ (b : G), Function.Injective (fun j : ℤ => b ^ j) → Nontrivial (Schreier.graph m b).end →
          ∀ (n : ℕ) (s : NormalType (LiftIncidence v (Schreier.Vertex b)) (Fin n)),
            EssentialForEdgePaths v b s →
            weight ≤ n ∧
            (n = weight → ∀ q : Positions n, cutTotalLength v a cut.cut cut.positions ≤
              hyperbolicLength (markedComplex words) n
                ((LiftedCell.incidenceCover v (Schreier.Vertex b)).project s) q) := by
  obtain ⟨rank, eval, words, valid, onto, simply, a, n, pattern, p, _, essential, _, _, _, _, least, shortest⟩ :=
    exists_four_point_surface_type_global_minimizer m one δ hyp noThree live₀ ends₀
  let v := markedVoltage eval words valid
  let _ : SimplyConnectedSpace (RegularCover v) := simply
  have base := markedComplex_preconnected words
  have loops (t : T) := marked_loop_of_surjective eval words valid onto (ev t)
  have connected := liftedGraph_preconnected v a.val m base loops
  obtain ⟨P⟩ := AxisPoles.nonempty_of_injective_zpow δ hyp a.property.1
  obtain ⟨A, cut, positions⟩ := exists_shortest_axis_of_two_relative_ends v m one base loops noThree
    P a.property.2
  obtain ⟨S, reference, number, shape, placed⟩ := exists_cut_of_shortest_edgeEssential_pattern
    v a.val p essential connected (least a) (shortest a)
  have sameWeight : (crossingEdges (liftedGraph v a.val) A.shore).ncard =
      (crossingEdges (liftedGraph v a.val) S).ncard :=
    le_antisymm (cut.weight S reference.cut) (reference.weight A.shore cut.cut)
  have numberWeight : (crossingEdges (liftedGraph v a.val) S).ncard = n :=
    (Nat.card_congr number).symm.trans (by simp)
  have cutWeight := sameWeight.trans numberWeight
  have lengthBound : cutTotalLength v a.val cut.cut cut.positions ≤
      hyperbolicLength (markedComplex words) n
        ((LiftedCell.incidenceCover v (Schreier.Vertex a.val)).project pattern) p := by
    have compare := cut.shortest S reference.cut reference.positions sameWeight.symm
    rwa [cutTotalLength_eq_numbered_hyperbolicLength v a.val reference.cut number reference.positions,
      ← shape, ← placed] at compare
  refine ⟨rank, eval, words, valid, onto, simply, a.val, P, A, cut, a.property.2, positions, ?_⟩
  intro b live ends k s allowed
  let b' : {b : G | Function.Injective (fun j : ℤ => b ^ j) ∧
      Nontrivial (Schreier.graph m b).end} := ⟨b, live, ends⟩
  change (crossingEdges (liftedGraph v a.val) A.shore).ncard ≤ k ∧ _
  refine ⟨cutWeight.symm ▸ least b' k s allowed, ?_⟩
  intro same
  have equal : k = n := same.trans cutWeight
  clear same
  subst k
  exact fun q => lengthBound.trans (shortest b' s q allowed)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_four_point_surface_type_global_shortest_axis
