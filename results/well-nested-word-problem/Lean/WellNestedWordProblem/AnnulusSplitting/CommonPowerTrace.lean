import WellNestedWordProblem.AnnulusSplitting.CutTraceProjection
import WellNestedWordProblem.AnnulusSplitting.SurfacePowerMinimum

/-! Compare two regular lifts by realizing their shortest cuts in a
common cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCommonPowerTrace {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

theorem cutGeodesicTrace_regular_of_power (n : ℕ) (p : CutEdge v a S → EdgePosition) :
    cutGeodesicTrace v 1 (powerCutPositions v a n p ∘ projectRegularCutEdge v (a^n)) =
      cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) := by
  rw [← cutGeodesicTrace_preimage_identity,← cutGeodesicTrace_preimage_power,
    ← cutGeodesicTrace_preimage_identity,preimage_preimage]
  have project :
      (fun z => v.mapTotalSheet (powerCosetToCoset a n) (v.mapTotalSheet (identityCosetToCoset (a^n)) z)) =
        v.mapTotalSheet (identityCosetToCoset a) := by
    funext z
    rcases z with ⟨x,s⟩
    induction s using Quotient.inductionOn
    rfl
  rw [project]

omit [Fintype V] in
theorem cutNormalType_power_preconnected (n : ℕ)
    (joined : (regularMidpointGraph v a S).Preconnected) :
    (cutNormalType v (a^n) (powerCutSide v a n S)).arcGraph.Preconnected := by
  have lifted : (regularMidpointGraph v (a^n) (powerCutSide v a n S)).Preconnected := by
    unfold regularCutSide
    change (midpointGraph v 1 (regularCutSide v (a^n) (powerCutSide v a n S))).Preconnected
    rwa [regularCutSide_power]
  refine arcGraph_preconnected_of_surjective_sheetMap v (identityCosetToCoset (a^n))
    (identityCosetToCoset_equivariant _) (identityCosetToCoset_onto _) ?_
  exact preconnected_arcGraph_of_cut_numbering (Equiv.refl _) (fun _ => rfl) lifted

variable {a} {b : G} {T : Set (V × Geometry.Schreier.Vertex b)}

theorem ShortestCut.regularGeodesicTrace_eq_or_disjoint_of_cover_eq
    (p : ShortestCut v a S) (q : ShortestCut v b T)
    (same : a = b) (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f)
    (arcsA : (cutNormalType v a S).arcGraph.Preconnected)
    (arcsB : (cutNormalType v b T).arcGraph.Preconnected) :
    let A := cutGeodesicTrace v 1 (p.positions ∘ projectRegularCutEdge v a)
    let B := cutGeodesicTrace v 1 (q.positions ∘ projectRegularCutEdge v b)
    A = B ∨ Disjoint A B := by
  subst b
  dsimp only
  rw [← cutGeodesicTrace_preimage_identity,← cutGeodesicTrace_preimage_identity]
  rcases ShortestCut.cutGeodesicTrace_eq_or_disjoint v a p q connected noThree arcsA arcsB with hit | apart
  · exact Or.inl (congrArg (fun Z => v.mapTotalSheet (identityCosetToCoset a) ⁻¹' Z) hit)
  · exact Or.inr (apart.preimage _)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.Geometry WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks
open WellNestedWordProblem.AnnulusSplitting.Presentation WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCommonPowerTrace {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

/-- For shortest cuts with a common positive period, comparison in the
cover of that period gives coincidence or disjointness in the regular cover. -/
theorem regularGeodesicTrace_eq_or_disjoint_of_common_positive_power
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    {a b : G} (liveA : Function.Injective (fun j : ℤ => a^j))
    (liveB : Function.Injective (fun j : ℤ => b^j))
    {n k : ℕ} (positiveA : 0 < n) (positiveB : 0 < k) (common : a^n = b^k)
    {S : Set (V × Schreier.Vertex a)} {U : Set (V × Schreier.Vertex b)}
    (p : ShortestCut v a S) (q : ShortestCut v b U)
    (arcA : (regularMidpointGraph v a S).Preconnected)
    (arcB : (regularMidpointGraph v b U).Preconnected) :
    let A := cutGeodesicTrace v 1 (p.positions ∘ projectRegularCutEdge v a)
    let B := cutGeodesicTrace v 1 (q.positions ∘ projectRegularCutEdge v b)
    A = B ∨ Disjoint A B := by
  obtain ⟨p',positionsA⟩ := shortestCut_powerLift_of_surfaceType v m one connected loops noThree liveA positiveA p
  obtain ⟨q',positionsB⟩ := shortestCut_powerLift_of_surfaceType v m one connected loops noThree liveB positiveB q
  have liveCommon : Function.Injective (fun j : ℤ => (a^n)^j) :=
    injective_zpow_iff_not_isOfFinOrder.mpr
      (fun finite => (injective_zpow_iff_not_isOfFinOrder.mp liveA) (finite.of_pow positiveA.ne'))
  have ends (h : ∃ f : Fin 3 → (liftedGraph v (a^n)).end, Function.Injective f) : False :=
    noThree (a^n) liveCommon (three_relative_ends_of_liftedGraph v m (a^n) connected loops h)
  have compare := ShortestCut.regularGeodesicTrace_eq_or_disjoint_of_cover_eq v p' q' common
    (liftedGraph_preconnected v (a^n) m connected loops) ends
    (cutNormalType_power_preconnected v a n arcA) (cutNormalType_power_preconnected v b k arcB)
  dsimp only at compare
  rwa [positionsA,positionsB,cutGeodesicTrace_regular_of_power,cutGeodesicTrace_regular_of_power] at compare

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.regularGeodesicTrace_eq_or_disjoint_of_common_positive_power
