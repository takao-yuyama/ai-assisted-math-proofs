import WellNestedWordProblem.AnnulusSplitting.CornerOrder
import WellNestedWordProblem.AnnulusSplitting.FixedPointCorners
import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! An orientation-preserving crossing constrains any axis of the
translating element on which it preserves or exchanges the sides. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 900000 in
/-- The essential-axis case of Scott–Swarup Lemma 8.5. If a positive
power of the translating element has a shortest axis whose signed
ideal sides the element permutes, it preserves them and both its poles
lie in one equal-sign corner of the crossing axes. -/
theorem preserving_crossing_poles_share_corner_of_periodic_axis
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a : G} (g : G)
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    (P : AxisPoles m a) (H : AxisPoles m g)
    (moveAB : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = B.idealSide m i)
    (trivialAB : ∀ n k : ℤ, a ^ n = (MulAut.conj g a) ^ k → a ^ n = 1)
    (meet : (A.trace ∩ B.trace).Nonempty) (s : Bool)
    (positiveAB : P.positive ∈ B.idealSide m (!s)) (positiveBA : (P.translatedBy δ hyp g).positive ∈ A.idealSide m s)
    {power : ℕ} (livePower : power ≠ 0) (C : LocallyShortestAxis v (g ^ power))
    (permutes : (∀ i : Bool, boundaryAction m δ hyp g '' C.idealSide m i = C.idealSide m i) ∨
      (∀ i : Bool, boundaryAction m δ hyp g '' C.idealSide m i = C.idealSide m (!i))) :
    (∃ i : Bool, H.positive ∈ A.idealSide m i ∩ B.idealSide m i ∧
      H.negative ∈ A.idealSide m i ∩ B.idealSide m i) ∧
      ∀ i : Bool, boundaryAction m δ hyp g '' C.idealSide m i = C.idealSide m i := by
  let α := boundaryAction m δ hyp
  let Q := P.translatedBy δ hyp g
  let R := H.positivePower livePower
  have moved : α g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have apartAB := P.disjoint_of_trivial_common_period Q δ hyp trivialAB
  have apartAR : Disjoint P.points R.points := P.disjoint_of_disjoint_translate H δ hyp (moved.symm ▸ apartAB)
  have apartBR : Disjoint Q.points R.points := by
    rw [← moved, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hR
    have fixedMoved := H.period_fixes δ hyp (show α g x ∈ H.points from hR)
    exact Set.disjoint_left.mp apartAR hx ((α g).injective fixedMoved ▸ hR)
  have trivialAC := P.trivial_common_period_of_disjoint R δ hyp apartAR
  have trivialBC := Q.trivial_common_period_of_disjoint R δ hyp apartBR
  have negativeBA : Q.negative ∈ A.idealSide m (!s) := by
    have reverse (n k : ℤ) (equal : (MulAut.conj g a) ^ n = a ^ k) : (MulAut.conj g a) ^ n = 1 :=
      equal.trans (trivialAB k n equal.symm)
    obtain ⟨t, pos, neg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp reverse
      (inter_comm A.trace B.trace ▸ meet)
    have off : Q.positive ∉ P.points := Set.disjoint_left.mp apartAB.symm (mem_insert _ _)
    exact A.sign_unique_off_poles P ambient dim δ hyp off pos positiveBA ▸ neg
  have cannotSwap {i : Bool} (pC : P.positive ∈ C.idealSide m i) (qC : Q.positive ∈ C.idealSide m i)
      (swap : ∀ j : Bool, α g '' C.idealSide m j = C.idealSide m (!j)) : False := by
    have other : Q.positive ∈ C.idealSide m (!i) := swap i ▸ mem_image_of_mem (α g) pC
    have off : Q.positive ∉ R.points := Set.disjoint_left.mp apartBR (mem_insert _ _)
    exact (Bool.eq_not_self i).mp (C.sign_unique_off_poles R ambient dim δ hyp off qC other)
  obtain ⟨⟨i, pos⟩, _, _⟩ := fixed_point_mem_equal_sign_ideal_corner A B P Q ambient dim δ hyp g
    moveAB moved apartAB (H.period_fixes δ hyp (mem_insert _ _))
  obtain ⟨⟨j, neg⟩, _, _⟩ := fixed_point_mem_equal_sign_ideal_corner A B P Q ambient dim δ hyp g
    moveAB moved apartAB (H.period_fixes δ hyp (mem_insert_of_mem _ (mem_singleton _)))
  have sameSign : j = i := by
    by_contra different
    have opposite := Bool.eq_not_of_ne different
    have other : H.negative ∈ A.idealSide m (!i) ∩ B.idealSide m (!i) := opposite ▸ neg
    rcases permutes with preserves | swap
    · have hit := A.traces_meet_of_poles_on_opposite_idealSides C P R ambient dim δ hyp trivialAC i pos.1 other.1
      have reverse (n k : ℤ) (equal : (g ^ power) ^ n = a ^ k) : (g ^ power) ^ n = 1 :=
        equal.trans (trivialAC k n equal.symm)
      have slide := translated_poles_mem_attracting_side_of_preserves ambient oneEnd dim δ hyp
        C A R P g H preserves reverse (inter_comm A.trace C.trace ▸ hit) i pos.1
      rw [moved] at slide
      have atPos := slide (show Q.positive ∈ Q.points from mem_insert _ _)
      have atNeg := slide (show Q.negative ∈ Q.points from mem_insert_of_mem _ (mem_singleton _))
      have off := Set.disjoint_left.mp apartAB.symm
      have eqPos := A.sign_unique_off_poles P ambient dim δ hyp (off (mem_insert _ _)) atPos positiveBA
      have eqNeg := A.sign_unique_off_poles P ambient dim δ hyp (off (mem_insert_of_mem _ (mem_singleton _)))
        atNeg negativeBA
      exact (Bool.eq_not_self s).mp (eqPos.symm.trans eqNeg)
    · have pIn : P.positive ∈ A.idealSide m s ∩ B.idealSide m (!s) :=
        ⟨A.poles_subset_idealSide P ambient dim δ hyp s (mem_insert _ _), positiveAB⟩
      have qIn : Q.positive ∈ A.idealSide m s ∩ B.idealSide m (!s) :=
        ⟨positiveBA, B.poles_subset_idealSide Q ambient dim δ hyp (!s) (mem_insert _ _)⟩
      have posB : R.positive ∈ B.idealSide m (!(!i)) := by
        change H.positive ∈ B.idealSide m (!(!i))
        simpa only [Bool.not_not] using pos.2
      obtain ⟨t, near, far⟩ := A.opposite_idealCorners_third_sides P B C Q R ambient oneEnd dim δ hyp
        trivialAB trivialAC trivialBC meet i (!i) ⟨pos.1, posB⟩ other
      by_cases equal : s = i
      · exact cannotSwap (near (equal ▸ pIn)) (near (equal ▸ qIn)) swap
      · have reverse := Bool.eq_not_of_ne equal
        exact cannotSwap (far (by simpa only [reverse, Bool.not_not] using pIn))
          (far (by simpa only [reverse, Bool.not_not] using qIn)) swap
  have negSame : H.negative ∈ A.idealSide m i ∩ B.idealSide m i := sameSign ▸ neg
  refine ⟨⟨i, pos, negSame⟩, ?_⟩
  refine permutes.resolve_right (fun swap => ?_)
  have existsAnchor : ∃ x ∈ Q.points, x ∈ A.idealSide m (!i) := by
    by_cases equal : (!i) = s
    · exact ⟨Q.positive, mem_insert _ _, equal.symm ▸ positiveBA⟩
    · exact ⟨Q.negative, mem_insert_of_mem _ (mem_singleton _),
        (Bool.eq_not_of_ne equal).symm ▸ negativeBA⟩
  obtain ⟨x, hQ, hA⟩ := existsAnchor
  have hB := B.poles_subset_idealSide Q ambient dim δ hyp (!i) hQ
  have hOff := Set.disjoint_left.mp apartBR hQ
  have cover : x ∈ C.idealSide m true ∪ C.idealSide m false :=
    (C.idealSide_properties R ambient dim δ hyp true).2.1.symm ▸ mem_univ _
  obtain ⟨t, hC⟩ : ∃ t : Bool, x ∈ C.idealSide m t :=
    cover.elim (fun hx => ⟨true, hx⟩) (fun hx => ⟨false, hx⟩)
  have posR : R.positive ∈ A.idealSide m (!(!i)) ∩ B.idealSide m (!(!i)) :=
    show H.positive ∈ A.idealSide m (!(!i)) ∩ B.idealSide m (!(!i)) from by
      simpa only [Bool.not_not] using pos
  have negR : R.negative ∈ A.idealSide m (!(!i)) ∩ B.idealSide m (!(!i)) :=
    show H.negative ∈ A.idealSide m (!(!i)) ∩ B.idealSide m (!(!i)) from by
      simpa only [Bool.not_not] using negSame
  have left := A.nested_idealSides_of_two_poles_in_same_side P C R ambient oneEnd dim δ hyp trivialAC (!i) t
    posR.1 negR.1 hA hC hOff
  have right := B.nested_idealSides_of_two_poles_in_same_side Q C R ambient oneEnd dim δ hyp trivialBC (!i) t
    posR.2 negR.2 hB hC hOff
  exact cannotSwap (left.1 (A.poles_subset_idealSide P ambient dim δ hyp (!i) (mem_insert _ _)))
    (right.1 (B.poles_subset_idealSide Q ambient dim δ hyp (!i) (mem_insert _ _))) swap

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.preserving_crossing_poles_share_corner_of_periodic_axis
