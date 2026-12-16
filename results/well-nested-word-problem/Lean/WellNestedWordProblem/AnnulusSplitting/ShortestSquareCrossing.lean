import WellNestedWordProblem.AnnulusSplitting.SquarePatternLength
import WellNestedWordProblem.AnnulusSplitting.ConjugateCutPositions
import WellNestedWordProblem.AnnulusSplitting.ShortestAxes
import WNPlaneCyclicIndex

/-! With distinct cut coordinates, a globally shortest cut in the square
cover of the least one-sided pattern excludes a good reversing crossing. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusShortestSquareCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

private def schreierLeftCosetEquiv (a : G) :
    Schreier.Vertex a ≃ G ⧸ Subgroup.zpowers a := by
  have groupEq : Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have quotientEq := congrArg (fun inst : Group G =>
    letI := inst
    Quotient (QuotientGroup.rightRel (Subgroup.zpowers a))) groupEq
  exact (Equiv.cast quotientEq).trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)

/-- A finite cut in the Schreier graph of one infinite cyclic subgroup
forces all cyclic-subgroup covers to have infinitely many sheets. -/
theorem infinite_sheets_of_cyclic_cut {a : G}
    (live : Function.Injective (fun j : ℤ => a ^ j))
    {S : Set (Schreier.Vertex a)} (cut : FiniteCut (Schreier.graph m a) S) (b : G) :
    Infinite (Schreier.Vertex b) := by
  apply not_finite_iff_infinite.mp
  intro finite
  let _ : Finite (G ⧸ Subgroup.zpowers b) := Finite.of_equiv _ (schreierLeftCosetEquiv b)
  let _ : (Subgroup.zpowers b).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let _ : Group.IsVirtuallyCyclic G := ⟨⟨Subgroup.zpowers b, inferInstance, inferInstance⟩⟩
  let _ : (Subgroup.zpowers a).FiniteIndex :=
    WNPlane.finite_index_of_infinite_axis a (injective_zpow_iff_not_isOfFinOrder.mp live)
  let _ : Finite (Schreier.Vertex a) := Finite.of_equiv _ (schreierLeftCosetEquiv a).symm
  exact cut.leftInfinite (Set.toFinite S)

/-- Under the surface-type relative-end bound, the globally least one-sided
pattern gives an actual shortest square axis. -/
theorem exists_shortest_square_axis_of_minimal_oneSidedPattern
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {a : G} (live : Function.Injective (fun j : ℤ => a ^ j))
    {S : Set (Schreier.Vertex a)} (cut : FiniteCut (Schreier.graph m a) S) :
    ∃ (_ : AxisPoles m (M.period ^ 2)) (A : LocallyShortestAxis v (M.period ^ 2))
      (c : ShortestCut v (M.period ^ 2) A.shore),
      A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2) := by
  let _ : Infinite (Schreier.Vertex (M.period ^ 2)) := infinite_sheets_of_cyclic_cut live cut _
  let _ : Infinite (V × Schreier.Vertex (M.period ^ 2)) :=
    Infinite.of_injective (fun x : Schreier.Vertex (M.period ^ 2) => (u, x)) (fun _ _ eq => congrArg Prod.snd eq)
  let _ := identityCover_simplyConnected v
  obtain ⟨_, doubled, _⟩ := M.exists_doubled_cut (liftedGraph_preconnected v 1 m base loops) (u, Schreier.vertex 1 1)
  let _ := graphLocallyFinite v (M.period ^ 2)
  have ends := (nontrivial_end_iff v (M.period ^ 2) m base loops).mp
    (nontrivial_end_of_finite_cut (liftedGraph_preconnected v (M.period ^ 2) m base loops) doubled)
  obtain ⟨P⟩ := AxisPoles.nonempty_of_injective_zpow δ hyp M.live
  let square := P.positivePower (show (2 : ℕ) ≠ 0 by decide)
  obtain ⟨A, c, positions⟩ := exists_shortest_axis_of_two_relative_ends v m one base loops noThree square ends
  exact ⟨square, A, c, positions⟩

/-- The doubled test cut controls the reference period, so a good
reversing crossing would violate the global one-sided minimum. -/
theorem not_good_reversing_crossing_of_shortest_square
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} {P : AxisPoles m (M.period ^ 2)}
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2))
    (distinct : Function.Injective (fun e => cutCoordinate v (M.period ^ 2) e (c.positions e)))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    P.positive ∉ N.middle.idealSide m s := by
  let _ := identityCover_simplyConnected v
  let _ : Infinite A.shore := c.cut.leftInfinite.to_subtype
  let _ : Infinite (V × Schreier.Vertex (M.period ^ 2)) :=
    Infinite.of_injective (fun x : A.shore => x.val) Subtype.val_injective
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨weight, length⟩ := M.shortestCut_bound ambient (u, Schreier.vertex 1 1) c
  have periodic := A.period_invariant_of_deck_translate N.middle positions N.trace_eq
  obtain ⟨pB, positionsB⟩ := exists_cutPositions_of_periodic_trace N.middle.positions periodic
  have comparison := A.cutComplexity_eq_of_deck_translate N.middle positions positionsB N.trace_eq
  refine not_good_reversing_crossing_of_doubled_minimum_bound M tf base loops oneEnd dim δ hyp noThree
    positions distinct N squareDisjoint previousDisjoint (comparison.1.trans_le weight) ?_
  intro q positionsQ same
  have change := A.cutComplexity_eq_of_deck_translate N.middle positions positionsQ N.trace_eq
  exact change.2.trans_le (length (change.1.symm.trans same))

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.not_good_reversing_crossing_of_shortest_square
#print axioms WellNestedWordProblem.Classification.exists_shortest_square_axis_of_minimal_oneSidedPattern
