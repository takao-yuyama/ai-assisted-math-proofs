import WellNestedWordProblem.AnnulusSplitting.PowerMinimum
import WellNestedWordProblem.AnnulusSplitting.CutTrackIntersection
import WellNestedWordProblem.AnnulusSplitting.SurfaceTrack
import WellNestedWordProblem.AnnulusSplitting.RegularLocalMinimum

/-! The power-cover comparison applies under the relative-end condition
of the surface-type branch of the algebraic annulus theorem. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.Geometry WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks
open WellNestedWordProblem.AnnulusSplitting.Presentation WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSurfacePowerMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

/-- The lift of a shortest cut to any positive-power cover is shortest in
the surface-type case. -/
theorem shortestCut_powerLift_of_surfaceType [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    {a : G} (live : Function.Injective (fun j : ℤ => a^j)) {n : ℕ} (positive : 0 < n)
    {S : Set (V × Schreier.Vertex a)} (down : ShortestCut v a S) :
    ∃ lift : ShortestCut v (a^n) (powerCutSide v a n S),
      lift.positions = powerCutPositions v a n down.positions := by
  have livePower : Function.Injective (fun j : ℤ => (a^n)^j) :=
    injective_zpow_iff_not_isOfFinOrder.mpr
      (fun finite => (injective_zpow_iff_not_isOfFinOrder.mp live) (finite.of_pow positive.ne'))
  apply ShortestCut.powerLift_of_oneEnded v a n down m one connected loops positive live
  exact fun ends => noThree (a^n) livePower (three_relative_ends_of_liftedGraph v m (a^n) connected loops ends)

/-- Numbering the lifted crossing edges gives a shortest essential
normal placement in the power cover, with the lifted positions. -/
theorem shortestEssentialPlacement_powerLift_of_surfaceType [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    {a : G} (live : Function.Injective (fun j : ℤ => a^j)) {n : ℕ} (positive : 0 < n)
    {S : Set (V × Schreier.Vertex a)} (down : ShortestCut v a S) :
    ∃ (k : ℕ) (numbering : Fin k ≃ CutEdge v (a^n) (powerCutSide v a n S)),
      ShortestEssentialNormalPlacement v (a^n) ((cutNormalType v (a^n) (powerCutSide v a n S)).reindex numbering)
        (fun i => cutCoordinate v (a^n) (numbering i) (powerCutPositions v a n down.positions (numbering i))) := by
  obtain ⟨lift,positions⟩ := shortestCut_powerLift_of_surfaceType v m one connected loops noThree live positive down
  let U := powerCutSide v a n S
  have joined := liftedGraph_preconnected v (a^n) m connected loops
  obtain ⟨k,_,q,essential,least,shortest⟩ :=
    exists_edgeEssential_hyperbolic_minimizer v (a^n) m one connected loops lift.cut
  obtain ⟨R,refCut,refNumber,refType,refPos⟩ :=
    exists_cut_of_shortest_edgeEssential_pattern v (a^n) q essential joined least shortest
  let _ := lift.cut.finite_crossingEdges.fintype
  let j := Fintype.card (CutEdge v (a^n) U)
  let number : Fin j ≃ CutEdge v (a^n) U := (Fintype.equivFin _).symm
  have liftWeight : (crossingEdges (liftedGraph v (a^n)) U).ncard = j :=
    (Nat.card_congr number).symm.trans (by simp)
  have refWeight : (crossingEdges (liftedGraph v (a^n)) R).ncard = k :=
    (Nat.card_congr refNumber).symm.trans (by simp)
  have equalWeight : (crossingEdges (liftedGraph v (a^n)) R).ncard =
      (crossingEdges (liftedGraph v (a^n)) U).ncard :=
    le_antisymm (refCut.weight _ lift.cut) (lift.weight _ refCut.cut)
  have length := lift.shortest _ refCut.cut refCut.positions equalWeight
  rw [cutTotalLength_eq_numbered_hyperbolicLength v (a^n) lift.cut number,
    cutTotalLength_eq_numbered_hyperbolicLength v (a^n) refCut.cut refNumber,← refType,← refPos] at length
  have counts : k = j := refWeight.symm.trans (equalWeight.trans liftWeight)
  refine ⟨j,number,?_⟩
  rw [← positions]
  refine ⟨(cutNormalType_essentialForEdgePaths v (a^n) U lift.cut joined).reindex v (a^n) number,?_,?_⟩
  · intro k' r ess
    exact counts.ge.trans (least k' r ess)
  · clear liftWeight refWeight equalWeight
    subst k
    intro r p ess
    exact length.trans (shortest r p ess)

/-- A shortest cut in the surface-type case gives a positioned cut in
the regular cover that is least among its finite replacements. -/
theorem shortestCut_regularLift_locallyShortest_of_surfaceType [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    {a : G} (live : Function.Injective (fun j : ℤ => a^j))
    {S : Set (V × Schreier.Vertex a)} (down : ShortestCut v a S) :
    LocallyShortestRegularCut v (regularCutSide v a S) (down.positions ∘ projectRegularCutEdge v a) :=
  ShortestCut.regularLift_locallyShortest_of_powerMinima v a down live
    (fun _ positive => shortestCut_powerLift_of_surfaceType v m one connected loops noThree live positive down)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.shortestCut_powerLift_of_surfaceType
#print axioms WellNestedWordProblem.Classification.shortestEssentialPlacement_powerLift_of_surfaceType
#print axioms WellNestedWordProblem.Classification.shortestCut_regularLift_locallyShortest_of_surfaceType
