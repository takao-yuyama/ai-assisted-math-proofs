import WellNestedWordProblem.AnnulusSplitting.GeometricAlternation
import WellNestedWordProblem.AnnulusSplitting.CrossingOrientation

/-! In the reversing configuration, the geometric alternating
regions are bounded by compact pieces of consecutive axes. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingGeometricPattern {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "Cover" => CosetCover v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 1700000 in
/-- The signed shores of a reversing crossing with a disjoint square
give two interlaced geometric sequences. One fundamental piece of the
separating boundary is the compact portion of the original axis
between its two neighbours. -/
theorem exists_geometric_alternation_of_reversing_crossing
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a g : G}
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (t : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m t)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m t) :
    ∃ s, let S := A.geometricSideOrbit g s
      (∀ x : Cover, ∃ e o : ℤ, (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧
        (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o)) ∧ IsCompact (clippedShoreBoundary S 0) := by
  let α := boundaryAction m δ hyp
  let Q := P.translatedBy δ hyp g
  let R := P.translatedBy δ hyp g⁻¹
  have rightInv (x : X) : α g (α g⁻¹ x) = x := by
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have leftInv (x : X) : α g⁻¹ (α g x) = x := by
    rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  obtain ⟨B, shoreB, traceB, movesB⟩ := A.exists_deck_translate_with_shore (m := m) δ hyp dim g
  obtain ⟨E, shoreE, traceE, movesE⟩ := A.exists_deck_translate_with_shore (m := m) δ hyp dim g⁻¹
  have hit : (A.trace ∩ B.trace).Nonempty := traceB.symm ▸ meet
  have moveP : α g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have apartB : Disjoint P.points Q.points := moveP ▸ apart
  have apartE : Disjoint P.points R.points := by
    rw [AxisPoles.translatedBy_points, Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.mp apart hy ⟨α g⁻¹ y, hx, rightInv y⟩
  have independentAB := P.trivial_common_period_of_disjoint Q δ hyp apartB
  have independentBA := Q.trivial_common_period_of_disjoint P δ hyp apartB.symm
  have posB : P.positive ∈ B.idealSide m t := movesB t ▸ ⟨_, backward, rightInv P.positive⟩
  have negB : P.negative ∈ B.idealSide m (!t) := by
    obtain ⟨i, pos, neg⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp independentAB hit
    have sign := B.sign_unique_off_poles Q ambient dim δ hyp
      (Set.disjoint_left.mp apartB (mem_insert _ _)) pos posB
    exact sign ▸ neg
  have negInA : Q.negative ∈ A.idealSide m (!t) := by
    obtain ⟨i, pos, neg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp independentBA
      (inter_comm A.trace B.trace ▸ hit)
    have sign := A.sign_unique_off_poles P ambient dim δ hyp
      (Set.disjoint_left.mp apartB.symm (mem_insert _ _)) pos forward
    exact sign ▸ neg
  have posE : P.positive ∈ E.idealSide m t := movesE t ▸ ⟨_, forward, leftInv P.positive⟩
  have negE : P.negative ∈ E.idealSide m (!t) := movesE (!t) ▸ ⟨_, negInA, leftInv P.negative⟩
  obtain ⟨s, pos, neg⟩ := poles_in_opposite_ideal_corners_of_reversing_crossing
    ambient oneEnd dim δ hyp g A B P H movesB independentAB hit t posB forward
  refine ⟨s, A.geometricSideOrbit_thresholds_of_disjoint_square P H ambient dim δ hyp
    (P.disjoint_of_disjoint_translate H δ hyp apart) s pos.1 neg.1 square, ?_⟩
  have prevSide : A.geometricSideOrbit g s (-1) = E.side s := by
    change v.mapTotalSheet (translateIdentity (g ^ (-1 : ℤ))⁻¹) ⁻¹' A.side s = E.side s
    rw [zpow_neg, zpow_one]
    exact (A.side_eq_deck_preimage E _ ambient dim traceE shoreE s).symm
  have nextSide : A.geometricSideOrbit g s 1 = B.side s := by
    change v.mapTotalSheet (translateIdentity (g ^ (1 : ℤ))⁻¹) ⁻¹' A.side s = B.side s
    rw [zpow_one]
    exact (A.side_eq_deck_preimage B _ ambient dim traceB shoreB s).symm
  unfold clippedShoreBoundary
  rw [zero_sub, zero_add, A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim,
    prevSide, nextSide]
  exact A.isCompact_clipped_trace E B P R Q ambient dim δ hyp apartE apartB s t posE posB negE negB

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_geometric_alternation_of_reversing_crossing
