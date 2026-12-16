import WellNestedWordProblem.AnnulusSplitting.LocalCutMinimum
import WellNestedWordProblem.AnnulusSplitting.FinitePowerPatch
import WellNestedWordProblem.AnnulusSplitting.PowerCoverComplexity

/-! Finite perturbations of a least-complexity track can be compared in a
high power cover. This is the finite-cut version of local least complexity
in Scott–Swarup Lemmas 7.7–7.8. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusRegularLocalMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (n : ℕ) {S : Set (V × Geometry.Schreier.Vertex a)}

theorem regularCutSide_power : regularCutSide v (a^n) (powerCutSide v a n S) = regularCutSide v a S := by
  ext x
  change powerGraphToCoset v a n (identityGraphToCoset v (a^n) x) ∈ S ↔ identityGraphToCoset v a x ∈ S
  rw [powerGraphToCoset_identity]

theorem regular_projected_position_power (p : CutEdge v a S → EdgePosition)
    (e : RegularCutEdge v (a^n) (powerCutSide v a n S)) (d : RegularCutEdge v a S) (same : e.val = d.val) :
    powerCutPositions v a n p (projectRegularCutEdge v (a^n) e) = p (projectRegularCutEdge v a d) := by
  apply congrArg p
  apply Subtype.ext
  change (powerGraphToCoset v a n (identityGraphToCoset v (a^n) e.val.1),
    powerGraphToCoset v a n (identityGraphToCoset v (a^n) e.val.2)) =
    (identityGraphToCoset v a d.val.1,identityGraphToCoset v a d.val.2)
  rw [same,powerGraphToCoset_identity,powerGraphToCoset_identity]

variable [Fintype V]

/-- If all positive-power lifts minimize complexity, the lift to the
regular cover minimizes complexity under finite replacements. -/
theorem ShortestCut.regularLift_locallyShortest_of_powerMinima (m : ShortestCut v a S)
    (live : Function.Injective (fun j : ℤ => a^j))
    (minima : ∀ k : ℕ, 0 < k → ∃ up : ShortestCut v (a^k) (powerCutSide v a k S),
      up.positions = powerCutPositions v a k m.positions) :
    LocallyShortestRegularCut v (regularCutSide v a S) (m.positions ∘ projectRegularCutEdge v a) := by
  intro F finite W q outside positions
  let _ := graphLocallyFinite v (1 : G)
  obtain ⟨M,large⟩ := identityGraphToCoset_power_injOn_eventually v a live
    (closedNeighborhood_finite (D := liftedGraph v (1 : G)) finite)
  let k := M + 1
  have win : k > M := Nat.lt_succ_self M
  obtain ⟨up,upPositions⟩ := minima k (Nat.zero_lt_succ M)
  have side := regularCutSide_power v a k (S := S)
  have outsideK (x : V × Geometry.Schreier.Vertex (1 : G)) (hx : x ∉ F) :
      x ∈ regularCutSide v (a^k) (powerCutSide v a k S) ↔ x ∈ W := by
    rw [side]
    exact outside x hx
  have liftedPositions (e : RegularCutEdge v (a^k) (powerCutSide v a k S))
      (d : RegularCutEdge v a S) (same : e.val = d.val) :
      up.positions (projectRegularCutEdge v (a^k) e) = m.positions (projectRegularCutEdge v a d) := by
    rw [upPositions]
    exact regular_projected_position_power v a k m.positions e d same
  have outsidePositions (e : RegularCutEdge v (a^k) (powerCutSide v a k S)) (d : CutEdge v 1 W)
      (hit : e.val = d.val) (untouched : e.val ∉ touchingEdges (liftedGraph v (1 : G)) F) :
      up.positions (projectRegularCutEdge v (a^k) e) = q d := by
    have was : e.val ∈ crossingEdges (liftedGraph v (1 : G)) (regularCutSide v a S) := by
      rw [← side]
      exact e.property
    let old : RegularCutEdge v a S := ⟨e.val,was⟩
    exact (liftedPositions e old rfl).trans (positions old d hit untouched)
  obtain ⟨weight,shortest⟩ := ShortestCut.le_localReplacement v (a^k) up finite (large k win)
    q outsideK outsidePositions
  have lengths : localCutLength v 1 finite (up.positions ∘ projectRegularCutEdge v (a^k)) =
      localCutLength v 1 finite (m.positions ∘ projectRegularCutEdge v a) := by
    unfold localCutLength
    apply Finset.sum_congr rfl
    intro f _
    have colours (i : f.base.val) :
        liftedCellVertex v 1 f i ∈ regularCutSide v (a^k) (powerCutSide v a k S) ↔
          liftedCellVertex v 1 f i ∈ regularCutSide v a S := by rw [side]
    apply cutFaceLength_congr_colors v 1 _ _ _ f colours
    intro i j hi hj
    exact liftedPositions (faceCrossingEdge v 1 _ hi hj)
      (faceCrossingEdge v 1 _ ((colours i).mp hi) (mt (colours j).mpr hj)) rfl
  rw [side] at weight
  refine ⟨weight,fun equal => ?_⟩
  rw [← lengths]
  exact shortest (by rw [side]; exact equal)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.regularLift_locallyShortest_of_powerMinima
