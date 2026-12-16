import WellNestedWordProblem.AnnulusSplitting.PreservingTraceOrbit
import WellNestedWordProblem.AnnulusSplitting.GeometricAlternation

/-! The boundary of a side in the preserving orbit is retained only
where neither neighboring open side covers it. At the reference axis
this gives a compact fragment. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

/-- The part of one boundary outside the two neighboring open sides. -/
def preservingShoreFragment {Y : Type} [TopologicalSpace Y] (D : ℤ → Set Y) (i : ℤ) : Set Y :=
  (closure (D i) \ D i) \ (D (i - 1) ∪ D (i + 1))

/-- Nonadjacent closed sides cannot cut away any additional part of
the kept fragment. -/
theorem preservingShoreFragment_eq_sdiff_union {Y : Type} [TopologicalSpace Y] (D : ℤ → Set Y)
    (apart : ∀ j k, j + 1 < k → Disjoint (closure (D j)) (closure (D k))) (i : ℤ) :
    preservingShoreFragment D i = closure (D i) \ ⋃ n, D n := by
  ext x
  constructor
  · intro h
    refine ⟨h.1.1, ?_⟩
    intro inUnion
    obtain ⟨j, on⟩ := mem_iUnion.mp inUnion
    by_cases left : j + 1 < i
    · exact Set.disjoint_left.mp (apart j i left) (subset_closure on) h.1.1
    by_cases right : i + 1 < j
    · exact Set.disjoint_left.mp (apart i j right) h.1.1 (subset_closure on)
    have near : j = i - 1 ∨ j = i ∨ j = i + 1 := by omega
    rcases near with rfl | rfl | rfl
    · exact h.2 (Or.inl on)
    · exact h.1.2 on
    · exact h.2 (Or.inr on)
  · intro h
    exact ⟨⟨h.1, fun on => h.2 (mem_iUnion.mpr ⟨i, on⟩)⟩, fun near =>
      near.elim (fun on => h.2 (mem_iUnion.mpr ⟨i - 1, on⟩)) (fun on => h.2 (mem_iUnion.mpr ⟨i + 1, on⟩))⟩

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingFragment {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "D" => liftedGraph v (1 : G)
local notation "Cover" => CosetCover v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

namespace LocallyShortestAxis

set_option maxHeartbeats 4100000 in
/-- In a preserving crossing each end of the reference trace lies
eventually inside the appropriate neighbor. What remains outside
both neighboring open sides is compact. -/
theorem isCompact_preservingShoreFragment [SimplyConnectedSpace (Presentation.RegularCover v)]
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s))
    (i : Bool) : IsCompact (preservingShoreFragment (A.geometricSideOrbit g i) 0) := by
  let α := boundaryAction m δ hyp
  let l := MulAut.conj g⁻¹ a
  let r := MulAut.conj g a
  obtain ⟨B, shoreB, traceB, movesB⟩ := A.exists_deck_translate_with_shore δ hyp dim g⁻¹
  obtain ⟨C, shoreC, traceC, movesC⟩ := A.exists_deck_translate_with_shore δ hyp dim g
  have alignB : A.geometricSideOrbit g i (-1) = B.side i := by
    change v.mapTotalSheet (translateIdentity (g ^ (-1 : ℤ))⁻¹) ⁻¹' A.side i = _
    rw [zpow_neg_one]
    exact (A.side_eq_deck_preimage B g⁻¹⁻¹ ambient dim traceB shoreB i).symm
  have alignC : A.geometricSideOrbit g i 1 = C.side i := by
    change v.mapTotalSheet (translateIdentity (g ^ (1 : ℤ))⁻¹) ⁻¹' A.side i = _
    rw [zpow_one]
    exact (A.side_eq_deck_preimage C g⁻¹ ambient dim traceC shoreC i).symm
  let Q := P.translatedBy δ hyp g⁻¹
  let R := P.translatedBy δ hyp g
  have apartR : Disjoint P.points R.points := (P.translatedBy_points δ hyp g).symm ▸ apart
  have apartQ : Disjoint P.points Q.points := by
    rw [AxisPoles.translatedBy_points]
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y, hy, rfl⟩
    have back : α g (α g⁻¹ y) = y := by
      rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    exact Set.disjoint_left.mp apart hy ⟨α g⁻¹ y, hx, back⟩
  obtain ⟨e, atNext, atPrev⟩ := A.exists_endpoint_order_of_preserving_crossing P ambient oneEnd dim δ hyp
    apart meet s forward backward (!i)
  rw [Bool.not_not] at atNext atPrev
  have endC : P.endpoint e ∈ C.idealSide m i := movesC i ▸ atNext
  have endB : P.endpoint (!e) ∈ B.idealSide m i := by
    rw [← movesB i]
    refine ⟨α g (P.endpoint (!e)), atPrev, ?_⟩
    rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have ends (j : Bool) :
      ∃ u w : Bool, P.endpoint j ∈ B.idealSide m u ∩ C.idealSide m w ∧ (u = i ∨ w = i) := by
    by_cases same : j = e
    · subst j
      have either : P.endpoint e ∈ B.idealSide m i ∪ B.idealSide m (!i) :=
        (B.idealSide_properties Q ambient dim δ hyp i).2.1.symm ▸ mem_univ _
      exact either.elim (fun here => ⟨i, i, ⟨here, endC⟩, Or.inr rfl⟩)
        (fun here => ⟨!i, i, ⟨here, endC⟩, Or.inr rfl⟩)
    · have other := Bool.eq_not_of_ne same
      have either : P.endpoint (!e) ∈ C.idealSide m i ∪ C.idealSide m (!i) :=
        (C.idealSide_properties R ambient dim δ hyp i).2.1.symm ▸ mem_univ _
      exact either.elim (fun here => ⟨i, i, other.symm ▸ ⟨endB, here⟩, Or.inl rfl⟩)
        (fun here => ⟨i, !i, other.symm ▸ ⟨endB, here⟩, Or.inl rfl⟩)
  obtain ⟨bp, cp, along, somewherePos⟩ := ends true
  obtain ⟨bn, cn, against, somewhereNeg⟩ := ends false
  obtain ⟨QB, convexB⟩ := Q.exists_quasiconvex δ hyp
  obtain ⟨QC, convexC⟩ := R.exists_quasiconvex δ hyp
  obtain ⟨S, compact, tails, _⟩ := exists_compact_of_regular_trace_in_ideal_corners v m a A.positions l r
    B.positions C.positions ambient dim δ QB QC hyp P.live convexB convexC
    (P.trivial_common_period_of_disjoint Q δ hyp apartQ) (P.trivial_common_period_of_disjoint R δ hyp apartR)
    A.finiteCut B.finiteCut C.finiteCut A.edge B.edge C.edge A.connected bp cp bn cn
    P.along P.against along against
  have intoUnion {u w : Bool} (one : u = i ∨ w = i) : B.side u ∩ C.side w ⊆ B.side i ∪ C.side i :=
    fun _ atBoth => one.elim (fun equal => Or.inl (equal ▸ atBoth.1)) (fun equal => Or.inr (equal ▸ atBoth.2))
  have eq : preservingShoreFragment (A.geometricSideOrbit g i) 0 = A.trace \ (B.side i ∪ C.side i) := by
    unfold preservingShoreFragment
    rw [zero_sub, zero_add, alignB, alignC, A.geometricSideOrbit_zero,
      closure_cutGeodesicSide_sdiff_eq_trace A.positions dim i]
  rw [eq]
  refine compact.of_isClosed_subset (isClosed_cutGeodesicTrace v 1 A.positions |>.sdiff
    ((isOpen_cutGeodesicSide v 1 B.positions dim i).union (isOpen_cutGeodesicSide v 1 C.positions dim i))) ?_
  intro x hx
  by_contra outside
  rcases tails ⟨hx.1, outside⟩ with atPos | atNeg
  · exact hx.2 (intoUnion somewherePos atPos)
  · exact hx.2 (intoUnion somewhereNeg atNeg)

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.preservingShoreFragment_eq_sdiff_union
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.isCompact_preservingShoreFragment
