import WellNestedWordProblem.AnnulusSplitting.ReversingPeriodicCut
import WellNestedWordProblem.AnnulusSplitting.SurfaceCrossingOrientation

/-! Relative ends obtained from the reversing periodic pattern of §9. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingCoverEnds {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

/-- The square of a reversing crossing with disjoint square translate has
at least two relative ends. This is the finite-cut conclusion of Lemma 9.2. -/
theorem square_relative_ends_of_reversing_crossing [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m s) :
    Nontrivial (Schreier.graph m (g ^ 2)).end := by
  have squareInt : Disjoint A.trace
      (v.mapTotalSheet (translateIdentity (g ^ ((2 : ℕ) : ℤ))⁻¹) ⁻¹' A.trace) := by
    simpa only [zpow_natCast] using square
  obtain ⟨U, cut⟩ := exists_squareCover_finiteCut_of_reversing_crossing
    (liftedGraph_preconnected v 1 m base loops) (identityCover_subsingleton_end v m one base loops)
    dim δ hyp A P H apart meet squareInt s forward backward
  let _ := graphLocallyFinite v (g ^ 2)
  exact (nontrivial_end_iff v (g ^ 2) m base loops).mp
    (nontrivial_end_of_finite_cut (liftedGraph_preconnected v (g ^ 2) m base loops) cut)

set_option maxHeartbeats 900000 in
/-- In the surface-type case, when the first translate crosses in the
reversing orientation, disjointness from the square is equivalent to
having some positive power with at least two relative ends. The square
itself is such a power. -/
theorem reversing_crossing_has_two_ended_power_iff_disjoint_square
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ a : G, Function.Injective (fun n : ℤ => a ^ n) → ¬ ThreeRelativeEnds m a)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m s) :
    (∃ n : ℕ, 0 < n ∧ Nontrivial (Schreier.graph m (g ^ n)).end) ↔
      Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace) := by
  refine ⟨?_, fun square => ⟨2, by decide,
    square_relative_ends_of_reversing_crossing one base loops dim δ hyp A P H apart meet square s forward backward⟩⟩
  obtain ⟨B, trace, moves⟩ := A.exists_deck_translate δ hyp dim g
  let Q := P.translatedBy δ hyp g
  have apartAB : Disjoint P.points Q.points := (P.translatedBy_points δ hyp g).symm ▸ apart
  have onB : P.positive ∈ B.idealSide m s := by
    rw [← moves s]
    refine ⟨boundaryAction m δ hyp g⁻¹ P.positive, backward, ?_⟩
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  exact (reversing_crossing_relative_ends_and_square one base loops noThree dim δ hyp g A B P H moves
    (P.trivial_common_period_of_disjoint Q δ hyp apartAB) (trace.symm ▸ meet) s onB forward).2

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.square_relative_ends_of_reversing_crossing
#print axioms WellNestedWordProblem.Classification.reversing_crossing_has_two_ended_power_iff_disjoint_square
