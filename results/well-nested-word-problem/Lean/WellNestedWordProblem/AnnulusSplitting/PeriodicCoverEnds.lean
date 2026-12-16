import WellNestedWordProblem.AnnulusSplitting.CrossingPowerEnds
import WellNestedWordProblem.AnnulusSplitting.PreservingPeriodicEnds

/-! The relative-end consequences of the periodic pattern argument
in §9, including disjointness of the square in the reversing case. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicCoverEnds {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

/-- If a shortest periodic axis crosses an independent translate,
the translating element has a positive power with at least two
relative ends. -/
theorem exists_two_ended_power_of_crossing [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ Nontrivial (Schreier.graph m (g ^ n)).end := by
  rcases exists_two_ended_power_or_preserving_crossing one base loops dim δ hyp A P H apart first with
    ends | ⟨n, positive, meet, later, s, forward, backward⟩
  · exact ends
  · have apartN := P.disjoint_positivePower_translate H δ hyp
      (P.disjoint_of_disjoint_translate H δ hyp apart) positive.ne'
    exact ⟨n, positive, preserving_crossing_relative_ends_of_disjoint_later_translates one base loops
      dim δ hyp A P (H.positivePower positive.ne') apartN meet later s forward backward⟩

/-- The conclusion of Scott–Swarup Corollary 9.4 for a reversing
crossing. The same argument also gives at least two relative ends in
the square cover, as used in §10. -/
theorem square_disjoint_and_relative_ends_of_reversing_crossing
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ a : G, Function.Injective (fun n : ℤ => a ^ n) → ¬ ThreeRelativeEnds m a)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m s) :
    Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace) ∧
      Nontrivial (Schreier.graph m (g ^ 2)).end := by
  have existsPower := exists_two_ended_power_of_crossing one base loops dim δ hyp A P H apart first
  have disjoint := (reversing_crossing_has_two_ended_power_iff_disjoint_square one base loops noThree
    dim δ hyp A P H apart first s forward backward).mp existsPower
  exact ⟨disjoint, square_relative_ends_of_reversing_crossing one base loops dim δ hyp A P H apart
    first disjoint s forward backward⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_two_ended_power_of_crossing
#print axioms WellNestedWordProblem.Classification.square_disjoint_and_relative_ends_of_reversing_crossing
