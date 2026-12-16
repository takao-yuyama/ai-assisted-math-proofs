import WellNestedWordProblem.AnnulusSplitting.PreservingFragment
import WellNestedWordProblem.AnnulusSplitting.GeometricAlternationDescent
import Mathlib.Topology.LocallyFinite

/-! The small sides of a preserving orbit escape locally in both
directions. The frontier of their union descends to the image of
one compact fragment in the cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

/-- The frontier of the open union consists of the retained pieces
when the sides are locally finite and distant closed sides are disjoint. -/
theorem frontier_iUnion_eq_iUnion_preservingShoreFragment {Y : Type} [TopologicalSpace Y]
    (D : ℤ → Set Y) (openSides : ∀ i, IsOpen (D i)) (finiteSides : LocallyFinite D)
    (apart : ∀ i j, i + 1 < j → Disjoint (closure (D i)) (closure (D j))) :
    frontier (⋃ i, D i) = ⋃ i, preservingShoreFragment D i := by
  rw [_root_.frontier, (isOpen_iUnion openSides).interior_eq, finiteSides.closure_iUnion]
  simp_rw [preservingShoreFragment_eq_sdiff_union D apart]
  ext x
  constructor
  · rintro ⟨near, off⟩
    obtain ⟨j, on⟩ := mem_iUnion.mp near
    exact mem_iUnion.mpr ⟨j, on, off⟩
  · intro h
    obtain ⟨j, on, off⟩ := mem_iUnion.mp h
    exact ⟨mem_iUnion.mpr ⟨j, on⟩, off⟩

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingFrontier {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

namespace LocallyShortestAxis

set_option maxHeartbeats 1900000 in
/-- If both poles of the period are on one ideal side, the translates
of the opposite open side are locally finite. -/
theorem locallyFinite_small_geometricSideOrbit
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (r : Bool) (positive : H.positive ∈ A.idealSide m r) (negative : H.negative ∈ A.idealSide m r) :
    LocallyFinite (A.geometricSideOrbit g (!r)) := by
  have posAway : H.positive ∉ P.points :=
    fun h => Set.disjoint_left.mp apart h (mem_insert _ _)
  have negAway : H.negative ∉ P.points :=
    fun h => Set.disjoint_left.mp apart h (mem_insert_of_mem _ (mem_singleton _))
  have invLive : Function.Injective (fun n : ℤ => g⁻¹ ^ n) := by
    intro i j equal
    exact H.live (by simpa only [inv_zpow, inv_inv] using congrArg (fun b : G => b⁻¹) equal)
  have sidesApart : Disjoint (A.side r) (A.side (!r)) := by
    cases r
    · exact (disjoint_cutGeodesicSides v 1 A.positions).symm
    · exact disjoint_cutGeodesicSides v 1 A.positions
  intro z
  obtain ⟨j, hj⟩ := exists_positive K z.1
  let x := vertexAt v 1 z j
  let U : Set Cover := {y | activeVertex v 1 y x}
  obtain ⟨N, later⟩ := A.eventually_activeStar_side_of_shadowed_powers P ambient dim δ hyp
    H.live H.along posAway r positive x
  obtain ⟨M, earlier⟩ := A.eventually_activeStar_side_of_shadowed_powers P ambient dim δ hyp
    invLive H.against negAway r negative x
  refine ⟨U, (isOpen_activeVertex v 1 x).mem_nhds (activeVertex_at v 1 hj),
    (Set.finite_Ioo (-(N : ℤ)) (M : ℤ)).subset ?_⟩
  intro k hk
  obtain ⟨y, sideY, activeY⟩ := hk
  change v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) y ∈ A.side (!r) at sideY
  constructor
  · by_contra! early
    let n := (-k).toNat
    have cast : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have powEq : (g ^ k)⁻¹ = g ^ n := by rw [← zpow_neg, ← cast, zpow_natCast]
    rw [powEq] at sideY
    exact Set.disjoint_left.mp sidesApart (later n (by omega) y activeY) sideY
  · by_contra! late
    let n := k.toNat
    have cast : (n : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have powEq : (g ^ k)⁻¹ = g⁻¹ ^ n := by rw [← cast, zpow_natCast, inv_pow]
    rw [powEq] at sideY
    exact Set.disjoint_left.mp sidesApart (earlier n (by omega) y activeY) sideY

set_option maxHeartbeats 1600000 in
/-- In the cyclic cover all retained pieces have the same image.
Consequently the image of the entire frontier comes from the
reference fragment. -/
theorem image_preserving_frontier_eq_initial_fragment {a : G}
    (A : LocallyShortestAxis v a) (g : G) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (finiteSides : LocallyFinite (A.geometricSideOrbit g i))
    (apart : ∀ j k, j + 1 < k → Disjoint (closure (A.geometricSideOrbit g i j))
      (closure (A.geometricSideOrbit g i k))) :
    let S := A.geometricSideOrbit g i
    let π := v.mapTotalSheet (identityCosetToCoset g)
    π '' frontier (⋃ n, S n) = π '' preservingShoreFragment S 0 := by
  let S := A.geometricSideOrbit g i
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let f (n : ℤ) := regularDeckHomeomorph v (g ^ n)
  have move (n : ℤ) : f n '' preservingShoreFragment S 0 = preservingShoreFragment S n := by
    have shift (j : ℤ) : f n '' S j = S (j + n) := A.image_geometricSideOrbit_deck g i j n
    simp only [preservingShoreFragment, Set.image_sdiff (f n).injective, Set.image_union,
      (f n).image_closure, shift, zero_sub, zero_add, neg_add_eq_sub, add_comm 1 n]
  have same (n : ℤ) (z : Cover) : π (f n z) = π z :=
    congrArg (fun t => (⟨z.1, t⟩ : CosetCover v g)) (identityCosetToCoset_translate_zpow g n z.2)
  change π '' frontier (⋃ n, S n) = π '' preservingShoreFragment S 0
  rw [frontier_iUnion_eq_iUnion_preservingShoreFragment S (A.isOpen_geometricSideOrbit g i dim) finiteSides apart]
  ext y
  constructor
  · rintro ⟨x, inOrbit, rfl⟩
    obtain ⟨n, on⟩ := mem_iUnion.mp inOrbit
    rw [← move n] at on
    obtain ⟨z, original, rfl⟩ := on
    exact ⟨z, original, (same n z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_iUnion.mpr ⟨0, hz⟩, rfl⟩

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.frontier_iUnion_eq_iUnion_preservingShoreFragment
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.locallyFinite_small_geometricSideOrbit
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.image_preserving_frontier_eq_initial_fragment
