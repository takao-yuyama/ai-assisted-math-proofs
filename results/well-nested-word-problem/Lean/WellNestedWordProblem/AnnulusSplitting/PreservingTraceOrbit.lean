import WellNestedWordProblem.AnnulusSplitting.FiniteSideChain
import WellNestedWordProblem.AnnulusSplitting.CornerOrder
import WellNestedWordProblem.AnnulusSplitting.TranslateNormalization
import WellNestedWordProblem.AnnulusSplitting.PreservingOrbitSides
import WellNestedWordProblem.AnnulusSplitting.PreservingSquarePoles
import WNGeometryBoundaryEnds

/-! A preserving crossing with a disjoint square meets only its two
neighbors in the deck orbit. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingTraceOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

namespace LocallyShortestAxis

set_option maxHeartbeats 2100000 in
/-- Order the reference poles so that one belongs to the small side
of the next translate and the translate of the other belongs to
the reference small side. -/
theorem exists_endpoint_order_of_preserving_crossing
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s)) (t : Bool) :
    ∃ e : Bool, P.endpoint e ∈ boundaryAction m δ hyp g '' A.idealSide m (!t) ∧
      boundaryAction m δ hyp g (P.endpoint (!e)) ∈ A.idealSide m (!t) := by
  let α := boundaryAction m δ hyp
  obtain ⟨B, traceB, movesB⟩ := A.exists_deck_translate δ hyp dim g
  let Q := P.translatedBy δ hyp g
  have apartAB : Disjoint P.points Q.points := (P.translatedBy_points δ hyp g).symm ▸ apart
  have hit : (A.trace ∩ B.trace).Nonempty := traceB.symm ▸ meet
  have forwardNeg : α g P.negative ∈ A.idealSide m (!s) := by
    obtain ⟨j, p, n⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp
      (Q.trivial_common_period_of_disjoint P δ hyp apartAB.symm) (inter_comm A.trace B.trace ▸ hit)
    have tag := A.sign_unique_off_poles P ambient dim δ hyp
      (Set.disjoint_left.mp apartAB.symm (mem_insert _ _)) p forward
    exact tag ▸ n
  have backB : P.positive ∈ B.idealSide m (!s) := movesB (!s) ▸ ⟨_, backward, by
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl⟩
  have negativeB : P.negative ∈ B.idealSide m s := by
    obtain ⟨j, p, n⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp
      (P.trivial_common_period_of_disjoint Q δ hyp apartAB) hit
    have tag := B.sign_unique_off_poles Q ambient dim δ hyp
      (Set.disjoint_left.mp apartAB (mem_insert _ _)) p backB
    simpa only [tag, Bool.not_not] using n
  by_cases same : s = t
  · subst t
    exact ⟨true, (movesB (!s)).symm ▸ backB, forwardNeg⟩
  · have other : s = !t := Bool.eq_not_of_ne same
    exact ⟨false, (movesB (!t)).symm ▸ (other ▸ negativeB), other ▸ forward⟩

set_option maxHeartbeats 7200000 in
/-- Under the preserving signs a good triple has no further positive
intersections. At a first further intersection all boundary points of
the finite union of small ideal sides would be interior to that union. -/
theorem disjoint_later_translates_of_preserving_crossing
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s)) :
    ∀ k : ℕ, 1 < k → Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) ⁻¹' A.trace) := by
  let α := boundaryAction m δ hyp
  let _ : Infinite G := Infinite.of_injective (fun j : ℤ => g ^ j) H.live
  let _ : ConnectedSpace X := connected_boundary m δ hyp one
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨t, positive, negative⟩ := poles_share_idealSide_of_preserving_crossing_disjoint_square
    ambient oneEnd dim δ hyp A P H apart meet square s forward backward
  obtain ⟨e, first, second⟩ := A.exists_endpoint_order_of_preserving_crossing
    P ambient oneEnd dim δ hyp apart meet s forward backward t
  let L (i : ℕ) : Set X := α (g ^ i) '' A.idealSide m (!t)
  let R (i : ℕ) : Set X := α (g ^ i) '' A.idealSide m t
  let p (i : ℕ) := α (g ^ i) (P.endpoint e)
  let q (i : ℕ) := α (g ^ i) (P.endpoint (!e))
  have oldSide := A.idealSide_properties P ambient dim δ hyp t
  have closedNew : IsClosed (A.idealSide m (!t)) := (A.idealSide_properties P ambient dim δ hyp (!t)).1
  have zero : L 0 = A.idealSide m (!t) := by
    simp only [L, pow_zero, map_one]
    exact Set.image_id _
  have closedL (i : ℕ) : IsClosed (L i) := (α (g ^ i)).isClosedMap _ closedNew
  have closedR (i : ℕ) : IsClosed (R i) := (α (g ^ i)).isClosedMap _ oldSide.1
  have cover (i : ℕ) : L i ∪ R i = univ := by
    dsimp only [L, R]
    rw [union_comm, ← Set.image_union, oldSide.2.1, Set.image_univ]
    exact (α (g ^ i)).surjective.range_eq
  have pair (i : ℕ) : α (g ^ i) '' P.points = {p i, q i} := by
    rw [P.points_eq_endpoints e, Set.image_pair]
  have boundary (i : ℕ) : L i ∩ R i = {p i, q i} := by
    dsimp only [L, R]
    rw [inter_comm, ← Set.image_inter (α (g ^ i)).injective, oldSide.2.2, pair]
  have shifts (S : Set X) (i j : ℕ) : α (g ^ i) '' (α (g ^ j) '' S) = α (g ^ (i + j)) '' S := by
    rw [Set.image_image, pow_add, map_mul]
    rfl
  have distinctPH := P.disjoint_of_disjoint_translate H δ hyp apart
  have orderedPairs {i j : ℕ} (order : i < j) : Disjoint ({p i, q i} : Set X) {p j, q j} := by
    have moved := disjoint_image_of_injective (α (g ^ i)).injective
      (P.disjoint_positivePower_translate H δ hyp distinctPH (by omega : j - i ≠ 0))
    rw [shifts, show i + (j - i) = j by omega, pair, pair] at moved
    exact moved
  have apartPairs (i j : ℕ) (ne : i ≠ j) : Disjoint ({p i, q i} : Set X) {p j, q j} :=
    (lt_or_gt_of_ne ne).elim orderedPairs (fun lt => (orderedPairs lt).symm)
  have next (i : ℕ) : p i ∈ L (i + 1) := by
    change α (g ^ i) (P.endpoint e) ∈ α (g ^ (i + 1)) '' A.idealSide m (!t)
    rw [← shifts _ i 1, pow_one]
    exact mem_image_of_mem _ first
  have previous (i : ℕ) : q (i + 1) ∈ L i := by
    change α (g ^ (i + 1)) (P.endpoint (!e)) ∈ α (g ^ i) '' A.idealSide m (!t)
    rw [pow_succ, map_mul, Homeomorph.mul_apply]
    exact mem_image_of_mem _ second
  have outside (i : ℕ) : H.positive ∉ L i := by
    rintro ⟨y, inSmall, atPole⟩
    have fixed := H.period_zpow_fixes δ hyp (i : ℤ) (mem_insert _ _ : H.positive ∈ H.points)
    rw [zpow_natCast] at fixed
    have same : y = H.positive := (α (g ^ i)).injective (atPole.trans fixed.symm)
    exact Set.disjoint_left.mp distinctPH
      (oldSide.2.2 ▸ (show H.positive ∈ A.idealSide m t ∩ A.idealSide m (!t) from ⟨positive, same ▸ inSmall⟩))
      (mem_insert _ _)
  have smallApart (i : ℕ) (nonzero : i ≠ 0)
      (disjoint : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ i)⁻¹) ⁻¹' A.trace)) :
      Disjoint (L 0) (L i) := by
    rw [zero]
    exact A.disjoint_small_idealSides_of_disjoint_power_trace P H ambient oneEnd dim δ hyp apart t
      positive negative i nonzero disjoint
  intro k big
  induction k using Nat.strong_induction_on with
  | h k earlier =>
    by_cases two : k = 2
    · subst k
      exact square
    have far : 2 < k := by omega
    have awayFirst := smallApart (k - 1) (by omega) (earlier (k - 1) (by omega) (by omega))
    have awayLast : Disjoint (L 1) (L k) := by
      have moved := disjoint_image_of_injective (α (g ^ (1 : ℕ))).injective awayFirst
      rw [zero] at moved
      change Disjoint (L 1) (α (g ^ (1 : ℕ)) '' (α (g ^ (k - 1)) '' A.idealSide m (!t))) at moved
      rwa [shifts, show 1 + (k - 1) = k by omega] at moved
    by_contra fails
    obtain ⟨B, traceB, movesB⟩ := A.exists_deck_translate δ hyp dim (g ^ k)
    let Q := P.translatedBy δ hyp (g ^ k)
    have apartAB : Disjoint P.points Q.points := (P.translatedBy_points δ hyp (g ^ k)).symm ▸
      P.disjoint_positivePower_translate H δ hyp distinctPH (by omega : k ≠ 0)
    have hit : (A.trace ∩ B.trace).Nonempty := traceB.symm ▸ Set.not_disjoint_iff.mp fails
    have poleZero : ({p 0, q 0} : Set X) = P.points := by
      rw [← pair]
      simp only [pow_zero, map_one]
      exact Set.image_id _
    have poleK : ({p k, q k} : Set X) = Q.points :=
      (pair k).symm.trans (P.translatedBy_points δ hyp (g ^ k)).symm
    have sideK : L k = B.idealSide m (!t) := movesB (!t)
    have atFirst : (({p 0, q 0} : Set X) ∩ L k).Nonempty := by
      rw [poleZero, sideK]
      obtain ⟨j, pos, neg⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp
        (P.trivial_common_period_of_disjoint Q δ hyp apartAB) hit
      by_cases same : j = t
      · exact ⟨P.negative, mem_insert_of_mem _ (mem_singleton _), by simpa only [same] using neg⟩
      · exact ⟨P.positive, mem_insert _ _, Bool.eq_not_of_ne same ▸ pos⟩
    have atLast : (({p k, q k} : Set X) ∩ L 0).Nonempty := by
      rw [poleK, zero]
      obtain ⟨j, pos, neg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp
        (Q.trivial_common_period_of_disjoint P δ hyp apartAB.symm) (inter_comm A.trace B.trace ▸ hit)
      by_cases same : j = t
      · exact ⟨Q.negative, mem_insert_of_mem _ (mem_singleton _), by simpa only [same] using neg⟩
      · exact ⟨Q.positive, mem_insert _ _, Bool.eq_not_of_ne same ▸ pos⟩
    exact not_crossing_of_finite_side_chain L R p q closedL closedR cover boundary apartPairs next previous
      k far (fun i _ => outside i) awayFirst awayLast atFirst atLast

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.disjoint_later_translates_of_preserving_crossing
