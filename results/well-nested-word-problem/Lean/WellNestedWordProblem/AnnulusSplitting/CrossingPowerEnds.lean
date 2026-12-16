import WellNestedWordProblem.AnnulusSplitting.CrossingPowers
import WellNestedWordProblem.AnnulusSplitting.ReversingCoverEnds

/-! Reduce the existence of a two-ended power cover to a preserving
crossing for which the square translate is disjoint. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingPowerEnds {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

set_option maxHeartbeats 1400000 in
/-- Take the greatest positive crossing power. If this crossing reverses
the signs, its square has at least two relative ends by the alternating
cut. In the preserving outcome every further positive translate is
disjoint, as required for the greatest-power case of Lemma 9.1. -/
theorem exists_two_ended_power_or_preserving_crossing [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    (∃ n : ℕ, 0 < n ∧ Nontrivial (Schreier.graph m (g ^ n)).end) ∨
      ∃ n : ℕ, 0 < n ∧
        (A.trace ∩ v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' A.trace).Nonempty ∧
        (∀ k : ℕ, 1 < k → Disjoint A.trace (v.mapTotalSheet (translateIdentity ((g ^ n) ^ k)⁻¹) ⁻¹' A.trace)) ∧
        ∃ s : Bool, boundaryAction m δ hyp (g ^ n) P.positive ∈ A.idealSide m s ∧
          boundaryAction m δ hyp (g ^ n)⁻¹ P.positive ∈ A.idealSide m (!s) := by
  let α := boundaryAction m δ hyp
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨n, positive, meet, after⟩ :=
    exists_greatest_deck_crossing_power ambient oneEnd dim δ hyp g A P H apart first
  have later (k : ℕ) (large : 1 < k) :
      Disjoint A.trace (v.mapTotalSheet (translateIdentity ((g ^ n) ^ k)⁻¹) ⁻¹' A.trace) := by
    rw [← pow_mul]
    exact after (n * k) (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left large positive)
  let R := H.positivePower positive.ne'
  have apartN := P.disjoint_positivePower_translate H δ hyp
    (P.disjoint_of_disjoint_translate H δ hyp apart) positive.ne'
  have choose (y) : ∃ s : Bool, y ∈ A.idealSide m s := by
    have sides := (A.idealSide_properties P ambient dim δ hyp true).2.1
    have member : y ∈ A.idealSide m true ∪ A.idealSide m false := sides.symm ▸ mem_univ y
    exact member.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨s, forward⟩ := choose (α (g ^ n) P.positive)
  obtain ⟨t, backward⟩ := choose (α (g ^ n)⁻¹ P.positive)
  by_cases equal : t = s
  · have ends := square_relative_ends_of_reversing_crossing one base loops dim δ hyp A P R
      apartN meet (later 2 (by decide)) s forward (equal ▸ backward)
    refine Or.inl ⟨n * 2, by omega, ?_⟩
    rw [pow_mul]
    exact ends
  · exact Or.inr ⟨n, positive, meet, later, s, forward, Bool.eq_not_of_ne equal ▸ backward⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_two_ended_power_or_preserving_crossing
