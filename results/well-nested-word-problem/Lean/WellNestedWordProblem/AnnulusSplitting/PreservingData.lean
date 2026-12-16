import WellNestedWordProblem.AnnulusSplitting.OppositeSquareTranslates
import WellNestedWordProblem.AnnulusSplitting.SurfaceCrossingOrientation

/-! In the absence of orientation-reversing periods, both translates
used to cut the middle axis are periods of two-ended cyclic covers. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingData {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

set_option maxHeartbeats 2200000 in
/-- In the preserving case, normalize an independent intersection so
that both outer traces miss the reference trace. The two fragment
periods have nontrivial relative ends in their original cyclic covers. -/
theorem exists_good_preserving_crossing_with_separating_periods
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ b : G, IsOfFinOrder b → b = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ b : G, Function.Injective (fun n : ℤ => b ^ n) → ¬ ThreeRelativeEnds m b)
    (preserving : ∀ b : G, Function.Injective (fun n : ℤ => b ^ n) →
      (∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (b ^ k)).end) →
      Nontrivial (Schreier.graph m b).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {g : G} (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ (s : Bool) (N : NormalizedAxisCrossing A P δ hyp s),
      P.positive ∈ N.middle.idealSide m (!s) ∧
      Disjoint A.trace N.squareTrace ∧ Disjoint A.trace N.previousTrace ∧
      Nontrivial (Schreier.graph m N.deck).end ∧
      Nontrivial (Schreier.graph m (N.deck * a⁻¹)).end := by
  obtain ⟨s, N, square, previous⟩ :=
    exists_good_crossing_with_disjoint_previous tf one base loops noThree dim δ hyp A P positions apart first
  let α := boundaryAction m δ hyp
  have apartN : Disjoint P.points (α N.deck '' P.points) :=
    P.translatedBy_points δ hyp N.deck ▸ N.apart
  obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf apartN
  have endsN := preserving N.deck H.live
    (exists_two_ended_power_of_crossing one base loops dim δ hyp A P H apartN (N.trace_eq ▸ N.meets))
  have notReversing : P.positive ∉ N.middle.idealSide m s := by
    intro reversing
    exact (reversing_crossing_relative_ends_and_square one base loops noThree dim δ hyp N.deck
      A N.middle P H N.sides_eq N.trivial_common_period N.meets s reversing N.forward).1 endsN
  have ambient := liftedGraph_preconnected v 1 m base loops
  have cover : P.positive ∈ N.middle.idealSide m s ∪ N.middle.idealSide m (!s) :=
    (N.middle.idealSide_properties N.poles ambient dim δ hyp s).2.1.symm ▸ mem_univ _
  let k := N.deck * a⁻¹
  obtain ⟨_, _, kTrace, _, kOnPoles⟩ := normalized_crossing_previous_transport dim δ hyp positions N
  have apartK : Disjoint P.points (α k '' P.points) := (Set.image_congr kOnPoles).symm ▸ apartN
  obtain ⟨Hk⟩ := P.nonempty_of_disjoint_translate δ hyp tf apartK
  have endsK := preserving k Hk.live
    (exists_two_ended_power_of_crossing one base loops dim δ hyp A P Hk apartK (kTrace ▸ N.meets))
  exact ⟨s, N, cover.resolve_left notReversing, square, previous, endsN, endsK⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_good_preserving_crossing_with_separating_periods
