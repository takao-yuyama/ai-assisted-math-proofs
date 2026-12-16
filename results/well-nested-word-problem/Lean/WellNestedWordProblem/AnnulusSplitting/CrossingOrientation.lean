import WellNestedWordProblem.AnnulusSplitting.CornerOrder
import WellNestedWordProblem.AnnulusSplitting.FixedPointCorners
import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! The poles of a deck transformation whose first crossing reverses orientation. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingOrientation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 600000 in
/-- Scott–Swarup Lemma 8.6 for independent locally shortest axes.
The induced signs on the two axes agree at each of the two positive
poles in an orientation-reversing crossing. The two poles of the
deck transformation then lie in the two equal-sign corners. -/
theorem poles_in_opposite_ideal_corners_of_reversing_crossing
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a : G} (g : G)
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    (P : AxisPoles m a) (H : AxisPoles m g)
    (moveAB : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = B.idealSide m i)
    (trivialAB : ∀ n k : ℤ, a ^ n = (MulAut.conj g a) ^ k → a ^ n = 1)
    (meet : (A.trace ∩ B.trace).Nonempty) (s : Bool)
    (positiveAB : P.positive ∈ B.idealSide m s) (positiveBA : (P.translatedBy δ hyp g).positive ∈ A.idealSide m s) :
    ∃ i : Bool, H.positive ∈ A.idealSide m i ∩ B.idealSide m i ∧
      H.negative ∈ A.idealSide m (!i) ∩ B.idealSide m (!i) := by
  let α := boundaryAction m δ hyp
  let b := MulAut.conj g a
  let Q := P.translatedBy δ hyp g
  obtain ⟨C, _, moveBC⟩ := B.exists_deck_translate δ hyp dim g
  let R := Q.translatedBy δ hyp g
  have movedAB : α g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have movedBC : α g '' Q.points = R.points := (Q.translatedBy_points δ hyp g).symm
  have apartAB := P.disjoint_of_trivial_common_period Q δ hyp trivialAB
  have apartAH : Disjoint P.points H.points :=
    P.disjoint_of_disjoint_translate H δ hyp (movedAB.symm ▸ apartAB)
  have apartBC : Disjoint Q.points R.points := by
    apply Set.disjoint_left.mpr
    intro z hzQ hzR
    obtain ⟨x, hx, eqX⟩ := movedAB.symm ▸ hzQ
    obtain ⟨y, hy, eqY⟩ := movedBC.symm ▸ hzR
    exact Set.disjoint_left.mp apartAB hx ((α g).injective (eqY.trans eqX.symm) ▸ hy)
  have apartAC : Disjoint P.points R.points := by
    rw [← movedBC, ← movedAB, Set.image_image]
    have comp : (α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g : BoundaryAtOne → BoundaryAtOne) =
        (α (g ^ 2) : BoundaryAtOne → BoundaryAtOne) := by
      funext z
      change α g (α g z) = α (g ^ 2) z
      rw [pow_two, map_mul, Homeomorph.mul_apply]
    change Disjoint P.points (((α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g : BoundaryAtOne → BoundaryAtOne)) '' P.points)
    rw [comp]
    exact P.disjoint_positivePower_translate H δ hyp apartAH (by decide : (2 : ℕ) ≠ 0)
  have trivialBA (n k : ℤ) (same : b ^ n = a ^ k) : b ^ n = 1 := same.trans (trivialAB k n same.symm)
  have trivialBC := Q.trivial_common_period_of_disjoint R δ hyp apartBC
  have trivialAC := P.trivial_common_period_of_disjoint R δ hyp apartAC
  have negativeAB : P.negative ∈ B.idealSide m (!s) := by
    obtain ⟨t, pos, neg⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp trivialAB meet
    have off : P.positive ∉ Q.points := Set.disjoint_left.mp apartAB (mem_insert _ _)
    have same := B.sign_unique_off_poles Q ambient dim δ hyp off pos positiveAB
    exact same ▸ neg
  have negativeBA : Q.negative ∈ A.idealSide m (!s) := by
    obtain ⟨t, pos, neg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp trivialBA
      (inter_comm A.trace B.trace ▸ meet)
    have off : Q.positive ∉ P.points := Set.disjoint_left.mp apartAB.symm (mem_insert _ _)
    have same := A.sign_unique_off_poles P ambient dim δ hyp off pos positiveBA
    exact same ▸ neg
  let selectedSide (p : Bool) := if p then s else !s
  have opposite (p : Bool) : selectedSide (!p) = !(selectedSide p) := by cases p <;> simp [selectedSide]
  have choosePole (i : Bool) : ∃ p : Bool, i = selectedSide p := by
    by_cases same : i = s
    · exact ⟨true, same⟩
    · exact ⟨false, Bool.eq_not_of_ne same⟩
  have positionP (p : Bool) : P.endpoint p ∈ B.idealSide m (selectedSide p) := by
    cases p
    · exact negativeAB
    · exact positiveAB
  have positionQinA (p : Bool) : Q.endpoint p ∈ A.idealSide m (selectedSide p) := by
    cases p
    · exact negativeBA
    · exact positiveBA
  have endpointAB (p : Bool) : Q.endpoint p = α g (P.endpoint p) := by cases p <;> rfl
  have endpointBC (p : Bool) : R.endpoint p = α g (Q.endpoint p) := by cases p <;> rfl
  have positionQinC (p : Bool) : Q.endpoint p ∈ C.idealSide m (selectedSide p) := by
    rw [endpointAB, ← moveBC]
    exact mem_image_of_mem _ (positionP p)
  have positionR (p : Bool) : R.endpoint p ∈ B.idealSide m (selectedSide p) := by
    rw [endpointBC, ← moveAB]
    exact mem_image_of_mem _ (positionQinA p)
  have imageCorner (i : Bool) :
      α g '' (A.idealSide m i ∩ B.idealSide m i) = B.idealSide m i ∩ C.idealSide m i := by
    rw [Set.image_inter (α g).injective, moveAB i, moveBC i]
  apply poles_in_opposite_ideal_corners_of_comparable_translates
    A B P Q ambient dim δ hyp g H trivialAB
  · intro i
    dsimp only
    rw [imageCorner]
    obtain ⟨p, hp⟩ := choosePole i
    rw [hp]
    have comparison := B.idealSide_pieces_comparable A C Q P R ambient oneEnd dim δ hyp trivialBA trivialBC
      trivialAC (selectedSide p) (selectedSide p) (selectedSide p) p p (positionP p)
      (opposite p ▸ positionP (!p)) (positionR p) (opposite p ▸ positionR (!p))
      (Q.endpoint_mem_points p) (Q.endpoint_mem_points (!p)) (positionQinA p) (positionQinC p)
      (opposite p ▸ positionQinA (!p)) (opposite p ▸ positionQinC (!p))
    rw [inter_comm (B.idealSide m (selectedSide p)) (A.idealSide m (selectedSide p))] at comparison
    exact comparison.symm
  · intro i
    obtain ⟨p, hp⟩ := choosePole i
    rw [hp]
    have atP := P.endpoint_mem_points p
    exact ⟨P.endpoint p, ⟨A.poles_subset_idealSide P ambient dim δ hyp (selectedSide p) atP, positionP p⟩,
      Set.disjoint_left.mp apartAH atP⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.poles_in_opposite_ideal_corners_of_reversing_crossing
