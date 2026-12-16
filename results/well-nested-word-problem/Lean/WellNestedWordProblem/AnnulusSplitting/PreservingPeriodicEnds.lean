import WellNestedWordProblem.AnnulusSplitting.PreservingTraceOrbit
import WellNestedWordProblem.AnnulusSplitting.IdealSideConnected
import WellNestedWordProblem.AnnulusSplitting.PeriodicBoundarySides
import WellNestedWordProblem.AnnulusSplitting.PreservingSquarePoles
import WellNestedWordProblem.AnnulusSplitting.SurfaceCrossingOrientation

/-! The preserving case needed at a greatest crossing power. The
periodic negative sides split the complement of the two fixed poles,
so the existing boundary-to-Schreier construction gives two ends. -/

namespace WellNestedWordProblem.Classification

open Set Filter Topology WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingPeriodicEnds {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "X" => Boundary (wordDistance m) (1 : G)

set_option maxHeartbeats 2350000 in
/-- The small ideal sides of a preserving periodic orbit form one
open side of the complement of the two poles. -/
theorem preserving_boundarySides_of_disjoint_later_translates
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (laterDisjoint : ∀ k : ℕ, 1 < k →
      Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s))
    (t : Bool) (positive : H.positive ∈ A.idealSide m t) (negative : H.negative ∈ A.idealSide m t) :
    ∃ S : BoundarySides H.positive H.negative,
      S.left = ⋃ i : ℤ, boundaryAction m δ hyp (g ^ i) '' A.idealSide m (!t) ∧
      ∀ k : ℤ, boundaryAction m δ hyp (g ^ k) '' S.left = S.left := by
  let α := boundaryAction m δ hyp
  let _ : T2Space X := hausdorff_boundary m δ hyp
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  let L₀ := A.idealSide m (!t)
  let L (i : ℤ) := α (g ^ i) '' L₀
  have posH : H.positive ∈ H.points := mem_insert _ _
  have negH : H.negative ∈ H.points := mem_insert_of_mem _ (mem_singleton _)
  have offP := (P.disjoint_of_disjoint_translate H δ hyp apart).symm
  have awayPos := Set.disjoint_left.mp offP posH
  have awayNeg := Set.disjoint_left.mp offP negH
  have side := A.idealSide_properties P ambient dim δ hyp t
  have outside₀ : H.positive ∉ L₀ ∧ H.negative ∉ L₀ :=
    ⟨fun hit => awayPos (side.2.2 ▸ ⟨positive, hit⟩), fun hit => awayNeg (side.2.2 ▸ ⟨negative, hit⟩)⟩
  have powFixed (k : ℤ) {x : X} (inH : x ∈ H.points) : α (g ^ k) x = x :=
    H.period_zpow_fixes δ hyp k inH
  have image_shift (W : Set X) (i j : ℤ) :
      α (g ^ i) '' (α (g ^ j) '' W) = α (g ^ (i + j)) '' W := by
    rw [Set.image_image, zpow_add, map_mul]
    rfl
  have shift (i j : ℤ) : α (g ^ i) '' L j = L (i + j) := image_shift L₀ i j
  have zero : L 0 = L₀ := by
    dsimp only [L]
    rw [zpow_zero, map_one]
    change id '' L₀ = L₀
    exact Set.image_id _
  have outside (i : ℤ) : H.positive ∉ L i ∧ H.negative ∉ L i := by
    have excludes {x : X} (inH : x ∈ H.points) (off : x ∉ L₀) : x ∉ L i := by
      rintro ⟨y, hy, eq⟩
      exact off (((α (g ^ i)).injective (eq.trans (powFixed i inH).symm)) ▸ hy)
    exact ⟨excludes posH outside₀.1, excludes negH outside₀.2⟩
  have closed₀ : IsClosed L₀ := (A.idealSide_properties P ambient dim δ hyp (!t)).1
  have closed (i : ℤ) : IsClosed (L i) := (α (g ^ i)).isClosedMap L₀ closed₀
  have reverseLive : Function.Injective (fun z : ℤ => g⁻¹ ^ z) := by
    intro i j eq
    exact H.live (by simpa only [inv_zpow, inv_inv] using congrArg (fun z : G => z⁻¹) eq)
  have reverseShadows : Shadows m (repr H.positive)
      (letI := Electric.Combing.toGroup G; fun n : ℕ => (g⁻¹)⁻¹ ^ n) := by
    simpa only [inv_inv] using H.along_metric
  have nePoles : H.positive ≠ H.negative := by
    obtain ⟨q, hq, back⟩ := opposite_endpoint m δ hyp H.positive
      (metricGroup_injective_zpowers H.live) H.along_metric
    have natInj : Function.Injective (letI := Electric.Combing.toGroup G; fun n : ℕ => g⁻¹ ^ n) := by
      rw [metricGroup_npowers]
      intro i j e
      have eq : (i : ℤ) = (j : ℤ) := reverseLive (by
        change (g⁻¹) ^ (i : ℤ) = (g⁻¹) ^ (j : ℤ)
        rw [zpow_natCast, zpow_natCast]
        exact e)
      exact_mod_cast eq
    have same := shadow_unique m δ hyp _ natInj back H.against_metric
    have eq : q = H.negative := by
      rw [← point_repr q, ← point_repr H.negative]
      exact Quotient.sound same
    exact (eq ▸ hq).symm
  have later (U : Set X) (openU : IsOpen U) (pos : H.positive ∈ U) :
      ∃ N : ℕ, ∀ n ≥ N, L (n : ℤ) ⊆ U := by
    obtain ⟨N, flows⟩ := north_south m δ hyp H.positive H.negative
      (metricGroup_injective_zpowers H.live) H.along_metric H.against_metric U L₀ᶜ
      openU pos closed₀.isOpen_compl outside₀.2
    refine ⟨N, fun n hn z h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := h
    have act := flows n hn y (fun h => h hy)
    change α (letI := Electric.Combing.toGroup G; g ^ n) y ∈ U at act
    rw [congrFun (metricGroup_npowers g) n] at act
    simpa only [zpow_natCast] using act
  have earlier (U : Set X) (openU : IsOpen U) (neg : H.negative ∈ U) :
      ∃ N : ℕ, ∀ n ≥ N, L (-(n : ℤ)) ⊆ U := by
    obtain ⟨N, flows⟩ := north_south m δ hyp H.negative H.positive
      (metricGroup_injective_zpowers reverseLive) H.against_metric reverseShadows U L₀ᶜ
      openU neg closed₀.isOpen_compl outside₀.1
    refine ⟨N, fun n hn z h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := h
    have act := flows n hn y (fun h => h hy)
    change α (letI := Electric.Combing.toGroup G; g⁻¹ ^ n) y ∈ U at act
    rw [congrFun (metricGroup_npowers g⁻¹) n] at act
    simpa only [zpow_neg, zpow_natCast, inv_pow] using act
  have nonempty : (L 0).Nonempty := by
    rw [zero]
    exact ⟨P.positive, A.poles_subset_idealSide P ambient dim δ hyp (!t) (mem_insert _ _)⟩
  have disjointAtZero (k : ℕ) (big : 1 < k) : Disjoint (L 0) (L k) := by
    rw [zero]
    have atK : L (k : ℤ) = α (g ^ k) '' L₀ := by simp only [L, zpow_natCast]
    rw [atK]
    exact A.disjoint_small_idealSides_of_disjoint_power_trace P H ambient oneEnd dim δ hyp
      apart t positive negative k (by omega) (laterDisjoint k big)
  have apartL (i j : ℤ) (lt : i + 1 < j) : Disjoint (L i) (L j) := by
    let k := (j - i).toNat
    have cast : (k : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
    have choices := disjoint_image_of_injective (α (g ^ i)).injective (disjointAtZero k (by omega))
    rwa [shift, shift, add_zero, cast, show i + (j - i) = j by omega] at choices
  obtain ⟨e, first, second⟩ := A.exists_endpoint_order_of_preserving_crossing
    P ambient oneEnd dim δ hyp apart meet s forward backward t
  have inNext : P.endpoint e ∈ L 1 := by simpa only [L, L₀, zpow_one] using first
  have inPrev : P.endpoint (!e) ∈ L (-1) := by
    refine ⟨α g (P.endpoint (!e)), second, ?_⟩
    rw [zpow_neg_one, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have neighbors {x : X} (p : x ∈ P.points) : x ∈ L (-1) ∨ x ∈ L 1 := by
    rw [P.points_eq_endpoints e] at p
    rcases p with p | p
    · exact Or.inr (p.symm ▸ inNext)
    · exact Or.inl ((mem_singleton_iff.mp p).symm ▸ inPrev)
  have apartPrev : Disjoint P.points (α (g ^ (-1 : ℤ)) '' P.points) := by
    rw [zpow_neg, zpow_one]
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.mp apart hy ⟨α g⁻¹ y, hx, by
      rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  have inside {z : X} {j : ℤ} (on : z ∈ L j) (away : z ∉ α (g ^ j) '' P.points) :
      z ∈ interior (L j) := by
    obtain ⟨x, hx, rfl⟩ := on
    have off : x ∉ P.points := fun h => away (mem_image_of_mem _ h)
    have outside : x ∉ A.idealSide m t := fun h => off (side.2.2 ▸ ⟨h, hx⟩)
    have enters : (A.idealSide m t)ᶜ ⊆ L₀ := by
      intro y yh
      have either : y ∈ A.idealSide m t ∪ L₀ := side.2.1.symm ▸ mem_univ y
      exact either.resolve_left yh
    have openN := (α (g ^ j)).isOpenMap _ side.1.isOpen_compl
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (openN.mem_nhds (mem_image_of_mem _ outside)) (image_mono enters))
  have inner (i : ℤ) (z : X) (h : z ∈ L i) : ∃ j : ℤ, z ∈ interior (L j) := by
    by_cases pole : z ∈ α (g ^ i) '' P.points
    · obtain ⟨x, hx, rfl⟩ := pole
      have existsSide : ∃ j : ℤ, x ∈ L j ∧ x ∉ α (g ^ j) '' P.points := by
        rcases neighbors hx with on | on
        · exact ⟨-1, on, Set.disjoint_left.mp apartPrev hx⟩
        · exact ⟨1, on, Set.disjoint_left.mp (by simpa only [zpow_one] using apart) hx⟩
      obtain ⟨j, on, away⟩ := existsSide
      refine ⟨i + j, inside (shift i j ▸ mem_image_of_mem _ on) ?_⟩
      rw [← image_shift P.points]
      exact fun h => away ((α (g ^ i)).injective.mem_set_image.mp h)
    · exact ⟨i, inside h pole⟩
  have seam (x : X) (h₁ : x ∈ A.idealSide m t) (h₂ : x ∈ L 0) : x ∈ L (-1) ∨ x ∈ L 1 := by
    rw [zero] at h₂
    exact neighbors (side.2.2 ▸ ⟨h₁, h₂⟩)
  obtain ⟨S, eqS⟩ := boundarySides_of_negativeSideOrbit nePoles
    (A.idealSide_isPreconnected P ambient oneEnd dim δ hyp t) positive negative outside closed
    apartL later earlier seam inner nonempty
  have invariant (k : ℤ) : α (g ^ k) '' S.left = S.left := by
    rw [eqS, Set.image_iUnion]
    simp_rw [shift]
    ext x
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨k + i, hi⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i - k, by rwa [show k + (i - k) = i by omega]⟩
  exact ⟨S, eqS, invariant⟩

set_option maxHeartbeats 2200000 in
/-- The preserving case of the greatest-power argument in §9. At a
greatest positive crossing power, all translates past the first are
disjoint, and the associated cyclic cover has at least two ends. -/
theorem preserving_crossing_relative_ends_of_disjoint_later_translates
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (laterDisjoint : ∀ k : ℕ, 1 < k →
      Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s)) :
    Nontrivial (Schreier.graph m g).end := by
  let α := boundaryAction m δ hyp
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨t, positive, negative⟩ := poles_share_idealSide_of_preserving_crossing_disjoint_square
    ambient oneEnd dim δ hyp A P H apart meet (laterDisjoint 2 (by decide)) s forward backward
  obtain ⟨S, _, invariant⟩ := preserving_boundarySides_of_disjoint_later_translates one base loops
    dim δ hyp A P H apart meet laterDisjoint s forward backward t positive negative
  apply Schreier.ends_from_sides m δ hyp (metricGroup_injective_zpowers H.live) H.along_metric H.against_metric S
  intro k x
  have groups : Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have same : (letI := Electric.Combing.toGroup G; g ^ k) = g ^ k :=
    congrArg (fun inst : Group G => letI := inst; g ^ k) groups
  change α (letI := Electric.Combing.toGroup G; g ^ k) x ∈ S.left ↔ x ∈ S.left
  rw [same]
  calc
    α (g ^ k) x ∈ S.left ↔ α (g ^ k) x ∈ α (g ^ k) '' S.left := by rw [invariant k]
    _ ↔ x ∈ S.left := (α (g ^ k)).injective.mem_set_image

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.preserving_crossing_relative_ends_of_disjoint_later_translates
#print axioms WellNestedWordProblem.Classification.preserving_boundarySides_of_disjoint_later_translates
