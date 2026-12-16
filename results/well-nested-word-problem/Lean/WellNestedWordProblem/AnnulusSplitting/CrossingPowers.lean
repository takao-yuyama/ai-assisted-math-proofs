import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! Crossings with positive powers eventually stop, as used in Lemma 9.3. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingPowers {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 2000000 in
/-- When the attracting pole is off the first axis's pole pair and the
repelling pole is off the second's, sufficiently large positive iterates
of the second axis are disjoint from the first. -/
theorem eventually_disjoint_deck_positive_iterates [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a b : G} (g : G)
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (H : AxisPoles m g)
    (positiveOff : H.positive ∉ P.points) (negativeOff : H.negative ∉ Q.points) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' B.trace) := by
  let α := boundaryAction m δ hyp
  let _ : T2Space BoundaryAtOne := hausdorff_boundary m δ hyp
  have existsSide : ∃ i : Bool, H.positive ∈ A.idealSide m i := by
    have cover : H.positive ∈ A.idealSide m true ∪ A.idealSide m false :=
      (A.idealSide_properties P ambient dim δ hyp true).2.1.symm ▸ mem_univ _
    exact cover.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨i, side⟩ := existsSide
  have outside : H.positive ∈ (A.idealSide m (!i))ᶜ := fun h =>
    positiveOff ((A.idealSide_properties P ambient dim δ hyp i).2.2 ▸
      (show H.positive ∈ A.idealSide m i ∩ A.idealSide m (!i) from ⟨side, h⟩))
  have closedPoles : IsClosed Q.points := ((Set.finite_singleton Q.negative).insert Q.positive).isClosed
  obtain ⟨N, reaches⟩ := north_south m δ hyp H.positive H.negative (metricGroup_injective_zpowers H.live)
    H.along_metric H.against_metric (A.idealSide m (!i))ᶜ Q.pointsᶜ
    (A.idealSide_properties P ambient dim δ hyp (!i)).1.isOpen_compl outside closedPoles.isOpen_compl negativeOff
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨C, trace, _⟩ := B.exists_deck_translate δ hyp dim (g ^ n)
  let R := Q.translatedBy δ hyp (g ^ n)
  have movedPoles : R.points ⊆ (A.idealSide m (!i))ᶜ := by
    rw [AxisPoles.translatedBy_points]
    rintro _ ⟨x, hx, rfl⟩
    have bound := reaches n hn x (fun h => h hx)
    change α (letI := Geometry.Electric.Combing.toGroup G; g ^ n) x ∈ (A.idealSide m (!i))ᶜ at bound
    rw [congrFun (metricGroup_npowers g) n] at bound
    exact bound
  have apart : Disjoint R.points P.points := by
    apply Set.disjoint_left.mpr
    intro x hR hP
    exact movedPoles hR (A.poles_subset_idealSide P ambient dim δ hyp (!i) hP)
  have trivial := R.trivial_common_period_of_disjoint P δ hyp apart
  rw [← trace]
  apply Set.disjoint_left.mpr
  intro x hA hC
  obtain ⟨j, positive, negative⟩ := C.poles_on_opposite_idealSides R A P ambient oneEnd dim δ hyp trivial
    ⟨x, hC, hA⟩
  by_cases same : j = i
  · exact movedPoles (mem_insert_of_mem _ (mem_singleton _)) (same ▸ negative)
  · exact movedPoles (mem_insert _ _) (Bool.eq_not_of_ne same ▸ positive)

/-- A first crossing with a deck translate admits a greatest positive
crossing power, provided the periodic axes have disjoint pole pairs. -/
theorem exists_greatest_deck_crossing_power [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a : G} (g : G)
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ (A.trace ∩ v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' A.trace).Nonempty ∧
      ∀ k : ℕ, n < k → Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) ⁻¹' A.trace) := by
  classical
  have off := (P.disjoint_of_disjoint_translate H δ hyp apart).symm
  obtain ⟨N, bound⟩ := eventually_disjoint_deck_positive_iterates ambient oneEnd dim δ hyp g A A P P H
    (Set.disjoint_left.mp off (mem_insert _ _)) (Set.disjoint_left.mp off (mem_insert_of_mem _ (mem_singleton _)))
  let moved (k : ℕ) := v.mapTotalSheet (translateIdentity (g ^ k)⁻¹) ⁻¹' A.trace
  let meets (k : ℕ) := (A.trace ∩ moved k).Nonempty
  let n := Nat.findGreatest meets (N + 1)
  have atOne : meets 1 := by simpa only [meets, moved, pow_one] using first
  refine ⟨n, Nat.le_findGreatest (by omega : 1 ≤ N + 1) atOne,
    Nat.findGreatest_spec (by omega : 1 ≤ N + 1) atOne, ?_⟩
  intro k later
  by_cases small : k ≤ N + 1
  · by_contra crosses
    have meetsK : meets k := Set.not_disjoint_iff.mp crosses
    exact (not_le_of_gt later) (Nat.le_findGreatest small meetsK)
  · exact bound k (by omega)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_disjoint_deck_positive_iterates
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_greatest_deck_crossing_power
