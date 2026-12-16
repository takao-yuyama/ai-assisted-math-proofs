import WellNestedWordProblem.AnnulusSplitting.AxisSides
import Mathlib.Order.Preorder.Finite

/-! Comparing the part of an ideal side cut off by different periodic axes. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCornerOrder {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
variable {a b c : G}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

namespace AxisPoles

/-- Select the positive pole for `true` and the negative pole for `false`. -/
def endpoint (P : AxisPoles m a) : Bool → BoundaryAtOne
  | true => P.positive
  | false => P.negative

theorem points_eq_endpoints (P : AxisPoles m a) (i : Bool) :
    P.points = {P.endpoint i, P.endpoint (!i)} := by
  cases i
  · exact Set.pair_comm _ _
  · rfl

theorem endpoint_mem_points (P : AxisPoles m a) (i : Bool) : P.endpoint i ∈ P.points := by
  rw [P.points_eq_endpoints i]
  exact mem_insert _ _

end AxisPoles

namespace LocallyShortestAxis

theorem traces_meet_of_poles_on_opposite_idealSides (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (i : Bool)
    (positive : Q.positive ∈ A.idealSide m i) (negative : Q.negative ∈ A.idealSide m (!i)) :
    (A.trace ∩ B.trace).Nonempty := by
  obtain ⟨QA, convexA⟩ := P.exists_quasiconvex δ hyp
  have reverse (k l : ℤ) (h : b ^ k = a ^ l) : b ^ k = 1 := h.trans (trivial l k h.symm)
  have different : i ≠ !i := by cases i <;> decide
  rw [inter_comm]
  exact regular_traces_meet_of_poles_on_opposite_ideal_sides v m b B.positions a A.positions ambient dim
    δ QA hyp Q.live convexA reverse B.finiteCut A.finiteCut B.edge A.edge B.connected i (!i) different
    Q.along Q.against positive negative

/-- Select one pole from each candidate axis on the same side of the
reference axis, with the remaining poles on the opposite side. If the
selected pole of the second lies on the chosen side of the first candidate,
that second candidate cuts off a smaller portion of the reference side. -/
theorem idealSide_piece_subset_of_selected_pole (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (C : LocallyShortestAxis v c) (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (trivialBC : ∀ i j : ℤ, b ^ i = c ^ j → b ^ i = 1) (i j k poleB poleC : Bool)
    (firstB : Q.endpoint poleB ∈ A.idealSide m i) (otherB : Q.endpoint (!poleB) ∈ A.idealSide m (!i))
    (firstC : R.endpoint poleC ∈ A.idealSide m i) (otherC : R.endpoint (!poleC) ∈ A.idealSide m (!i))
    (near : R.endpoint poleC ∈ B.idealSide m j) {x : BoundaryAtOne}
    (xA : x ∈ A.idealSide m i) (xB : x ∈ B.idealSide m (!j)) (xC : x ∈ C.idealSide m (!k))
    (offC : x ∉ R.points) :
    A.idealSide m i ∩ C.idealSide m k ⊆ A.idealSide m i ∩ B.idealSide m j ∧
      Q.endpoint poleB ∉ C.idealSide m k := by
  have far : A.idealSide m i ∩ B.idealSide m (!j) ⊆ C.idealSide m (!k) := by
    by_cases otherNear : R.endpoint (!poleC) ∈ B.idealSide m j
    · have both : R.positive ∈ B.idealSide m j ∧ R.negative ∈ B.idealSide m j := by
        cases poleC
        · exact ⟨otherNear, near⟩
        · exact ⟨near, otherNear⟩
      have nested := B.nested_idealSides_of_two_poles_in_same_side Q C R ambient oneEnd dim δ hyp trivialBC
        (!j) (!k) (by simpa only [Bool.not_not] using both.1) (by simpa only [Bool.not_not] using both.2) xB xC offC
      exact fun _ h => nested.1 h.2
    · have otherFar : R.endpoint (!poleC) ∈ B.idealSide m (!j) :=
        ((B.idealSide_properties Q ambient dim δ hyp j).2.1.symm ▸ mem_univ _ :
          R.endpoint (!poleC) ∈ B.idealSide m j ∪ B.idealSide m (!j)).resolve_left otherNear
      have meet : (A.trace ∩ B.trace).Nonempty := by
        cases poleB
        · exact A.traces_meet_of_poles_on_opposite_idealSides B P Q ambient dim δ hyp trivialAB (!i) otherB
            (by simpa only [Bool.not_not, AxisPoles.endpoint] using firstB)
        · exact A.traces_meet_of_poles_on_opposite_idealSides B P Q ambient dim δ hyp trivialAB i firstB otherB
      have existsSide : ∃ l, A.idealSide m i ∩ B.idealSide m (!j) ⊆ C.idealSide m l := by
        cases poleC
        · obtain ⟨l, _, side⟩ := A.opposite_idealCorners_third_sides P B C Q R ambient oneEnd dim δ hyp
            trivialAB trivialAC trivialBC meet (!i) j ⟨otherC, otherFar⟩
            ⟨by simpa only [Bool.not_not, AxisPoles.endpoint] using firstC, near⟩
          exact ⟨!l, by simpa only [Bool.not_not] using side⟩
        · obtain ⟨l, side, _⟩ := A.opposite_idealCorners_third_sides P B C Q R ambient oneEnd dim δ hyp
            trivialAB trivialAC trivialBC meet i (!j) ⟨firstC, by simpa only [Bool.not_not, AxisPoles.endpoint] using near⟩
            ⟨otherC, otherFar⟩
          exact ⟨l, side⟩
      obtain ⟨l, side⟩ := existsSide
      have sign := C.sign_unique_off_poles R ambient dim δ hyp offC (side ⟨xA, xB⟩) xC
      exact sign ▸ side
  have apartAC := Set.disjoint_left.mp (P.disjoint_of_trivial_common_period R δ hyp trivialAC)
  have apartBC := Set.disjoint_left.mp (Q.disjoint_of_trivial_common_period R δ hyp trivialBC)
  have atPoleB := Q.endpoint_mem_points poleB
  have atPoleC := R.endpoint_mem_points poleC
  have atOtherC := R.endpoint_mem_points (!poleC)
  have not_both (l : Bool) : l ≠ !l := by cases l <;> decide
  refine ⟨?_, fun h => not_both k (C.sign_unique_off_poles R ambient dim δ hyp (apartBC atPoleB) h
    (far ⟨firstB, B.poles_subset_idealSide Q ambient dim δ hyp (!j) atPoleB⟩))⟩
  intro z hz
  refine ⟨hz.1, ?_⟩
  apply ((B.idealSide_properties Q ambient dim δ hyp j).2.1.symm ▸ mem_univ z :
    z ∈ B.idealSide m j ∪ B.idealSide m (!j)).resolve_right
  intro zFar
  have pole := (C.idealSide_properties R ambient dim δ hyp k).2.2 ▸
    (show z ∈ C.idealSide m k ∩ C.idealSide m (!k) from ⟨hz.2, far ⟨hz.1, zFar⟩⟩)
  rw [R.points_eq_endpoints poleC] at pole
  rcases pole with rfl | isOther
  · exact not_both j (B.sign_unique_off_poles Q ambient dim δ hyp (fun h => apartBC h atPoleC) near zFar)
  · have eq := mem_singleton_iff.mp isOther
    exact not_both i (A.sign_unique_off_poles P ambient dim δ hyp (fun h => apartAC h atOtherC) (eq ▸ hz.1) otherC)

/-- The selected-pole comparison with both candidates oriented positively. -/
theorem idealSide_piece_subset_of_candidate_pole (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (C : LocallyShortestAxis v c) (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (trivialBC : ∀ i j : ℤ, b ^ i = c ^ j → b ^ i = 1) (i j k : Bool)
    (posB : Q.positive ∈ A.idealSide m i) (negB : Q.negative ∈ A.idealSide m (!i))
    (posC : R.positive ∈ A.idealSide m i) (negC : R.negative ∈ A.idealSide m (!i))
    (near : R.positive ∈ B.idealSide m j) {x : BoundaryAtOne}
    (xA : x ∈ A.idealSide m i) (xB : x ∈ B.idealSide m (!j)) (xC : x ∈ C.idealSide m (!k))
    (offC : x ∉ R.points) :
    A.idealSide m i ∩ C.idealSide m k ⊆ A.idealSide m i ∩ B.idealSide m j ∧
      Q.positive ∉ C.idealSide m k :=
  A.idealSide_piece_subset_of_selected_pole B C P Q R ambient oneEnd dim δ hyp trivialAB trivialAC trivialBC
    i j k true true posB negB posC negC near xA xB xC offC

/-- Two axes cut off comparable pieces of a reference side when they
put each pole of the reference axis on the same chosen sides. -/
theorem idealSide_pieces_comparable (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (C : LocallyShortestAxis v c) (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (trivialBC : ∀ i j : ℤ, b ^ i = c ^ j → b ^ i = 1) (i j k poleB poleC : Bool)
    (firstB : Q.endpoint poleB ∈ A.idealSide m i) (otherB : Q.endpoint (!poleB) ∈ A.idealSide m (!i))
    (firstC : R.endpoint poleC ∈ A.idealSide m i) (otherC : R.endpoint (!poleC) ∈ A.idealSide m (!i))
    {x y : BoundaryAtOne} (xPole : x ∈ P.points) (yPole : y ∈ P.points)
    (xB : x ∈ B.idealSide m j) (xC : x ∈ C.idealSide m k)
    (yB : y ∈ B.idealSide m (!j)) (yC : y ∈ C.idealSide m (!k)) :
    A.idealSide m i ∩ B.idealSide m j ⊆ A.idealSide m i ∩ C.idealSide m k ∨
      A.idealSide m i ∩ C.idealSide m k ⊆ A.idealSide m i ∩ B.idealSide m j := by
  have xA := A.poles_subset_idealSide P ambient dim δ hyp i xPole
  have yA := A.poles_subset_idealSide P ambient dim δ hyp i yPole
  have offC := Set.disjoint_left.mp (P.disjoint_of_trivial_common_period R δ hyp trivialAC)
  by_cases near : R.endpoint poleC ∈ B.idealSide m j
  · exact Or.inr (A.idealSide_piece_subset_of_selected_pole B C P Q R ambient oneEnd dim δ hyp
      trivialAB trivialAC trivialBC i j k poleB poleC firstB otherB firstC otherC near yA yB yC (offC yPole)).1
  · have far : R.endpoint poleC ∈ B.idealSide m (!j) :=
      ((B.idealSide_properties Q ambient dim δ hyp j).2.1.symm ▸ mem_univ _ :
        R.endpoint poleC ∈ B.idealSide m j ∪ B.idealSide m (!j)).resolve_left near
    have opposite := (A.idealSide_piece_subset_of_selected_pole B C P Q R ambient oneEnd dim δ hyp
      trivialAB trivialAC trivialBC i (!j) (!k) poleB poleC firstB otherB firstC otherC far xA
      (by simpa only [Bool.not_not] using xB) (by simpa only [Bool.not_not] using xC) (offC xPole)).2
    have nearB : Q.endpoint poleB ∈ C.idealSide m k :=
      ((C.idealSide_properties R ambient dim δ hyp k).2.1.symm ▸ mem_univ _ :
        Q.endpoint poleB ∈ C.idealSide m k ∪ C.idealSide m (!k)).resolve_right opposite
    have reverse (n l : ℤ) (equal : c ^ n = b ^ l) : c ^ n = 1 := equal.trans (trivialBC l n equal.symm)
    have offB := Set.disjoint_left.mp (P.disjoint_of_trivial_common_period Q δ hyp trivialAB)
    exact Or.inl (A.idealSide_piece_subset_of_selected_pole C B P R Q ambient oneEnd dim δ hyp
      trivialAC trivialAB reverse i k j poleC poleB firstC otherC firstB otherB nearB yA yC yB (offB yPole)).1

end LocallyShortestAxis

/-- Lemma 8.7 for a finite family of axes with pairwise independent periods.
Each candidate may contribute either signed pole to the chosen corner.
The portion at the reference pole contains the selected pole of the
nearest candidate and excludes the other reference pole. -/
theorem exists_nearest_candidate_endpoint_in_ideal_corner
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (P : AxisPoles m a) (Q : AxisPoles m b)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (meet : (A.trace ∩ B.trace).Nonempty)
    (i j : Bool) {p q : BoundaryAtOne} (poleP : p ∈ P.points) (pB : p ∈ B.idealSide m j)
    (poleQ : q ∈ Q.points) (qA : q ∈ A.idealSide m i)
    {I : Type} [Finite I] [Nonempty I] {period : I → G}
    (axes : ∀ d, LocallyShortestAxis v (period d)) (poles : ∀ d, AxisPoles m (period d))
    (trivialA : ∀ d (n k : ℤ), a ^ n = period d ^ k → a ^ n = 1)
    (trivialB : ∀ d (n k : ℤ), b ^ n = period d ^ k → b ^ n = 1)
    (trivialPair : ∀ d e, d ≠ e → ∀ n k : ℤ, period d ^ n = period e ^ k → period d ^ n = 1)
    (endpointSign : I → Bool)
    (chosen : ∀ d, (poles d).endpoint (endpointSign d) ∈ A.idealSide m i ∩ B.idealSide m j)
    (other : ∀ d, (poles d).endpoint (!(endpointSign d)) ∈ A.idealSide m (!i) ∩ B.idealSide m (!j)) :
    ∃ d : I, ∃ s : Bool,
      let W := (A.idealSide m i ∩ B.idealSide m j) ∩ (axes d).idealSide m s
      p ∈ W ∧ (poles d).endpoint (endpointSign d) ∈ W ∧ q ∉ W ∧
        ∀ e : I, e ≠ d → Disjoint (poles e).points W := by
  have existsSign (d : I) : ∃ s, A.idealSide m i ∩ B.idealSide m (!j) ⊆ (axes d).idealSide m s ∧
      A.idealSide m (!i) ∩ B.idealSide m j ⊆ (axes d).idealSide m (!s) := by
    cases selected : endpointSign d with
    | false =>
      obtain ⟨s, left, right⟩ := A.opposite_idealCorners_third_sides P B (axes d) Q (poles d)
        ambient oneEnd dim δ hyp trivialAB (trivialA d) (trivialB d) meet (!i) j
        (by simpa only [selected, Bool.not_false, AxisPoles.endpoint] using other d)
        (by simpa only [selected, AxisPoles.endpoint, Bool.not_not] using chosen d)
      exact ⟨!s, by simpa only [Bool.not_not] using right, by simpa only [Bool.not_not] using left⟩
    | true =>
      obtain ⟨s, left, right⟩ := A.opposite_idealCorners_third_sides P B (axes d) Q (poles d)
        ambient oneEnd dim δ hyp trivialAB (trivialA d) (trivialB d) meet i (!j)
        (by simpa only [selected, AxisPoles.endpoint, Bool.not_not] using chosen d)
        (by simpa only [selected, Bool.not_true, AxisPoles.endpoint] using other d)
      exact ⟨s, left, by simpa only [Bool.not_not] using right⟩
  choose far sides using existsSign
  let W (d : I) := (A.idealSide m i ∩ B.idealSide m j) ∩ (axes d).idealSide m (!(far d))
  have pIn (d : I) : p ∈ W d := ⟨⟨A.poles_subset_idealSide P ambient dim δ hyp i poleP, pB⟩,
    (sides d).2 ⟨A.poles_subset_idealSide P ambient dim δ hyp (!i) poleP, pB⟩⟩
  have qFar (d : I) : q ∈ (axes d).idealSide m (far d) :=
    (sides d).1 ⟨qA, B.poles_subset_idealSide Q ambient dim δ hyp (!j) poleQ⟩
  have off (d : I) : q ∉ (poles d).points :=
    Set.disjoint_left.mp (Q.disjoint_of_trivial_common_period (poles d) δ hyp (trivialB d)) poleQ
  have nearIn (d : I) : (poles d).endpoint (endpointSign d) ∈ W d :=
    ⟨chosen d, (axes d).poles_subset_idealSide (poles d) ambient dim δ hyp (!(far d))
      ((poles d).endpoint_mem_points (endpointSign d))⟩
  obtain ⟨d, smallest⟩ := Set.Finite.exists_minimalFor W univ Set.finite_univ Set.univ_nonempty
  refine ⟨d, !(far d), pIn d, nearIn d, fun h => ?_, fun e different => Set.disjoint_left.mpr ?_⟩
  · exact (Bool.eq_not_self (far d)).mp
      ((axes d).sign_unique_off_poles (poles d) ambient dim δ hyp (off d) (qFar d) h.2)
  intro z pole atW
  rw [(poles e).points_eq_endpoints (endpointSign e)] at pole
  rcases pole with rfl | atNeg
  · have smaller := A.idealSide_piece_subset_of_selected_pole (axes d) (axes e) P (poles d) (poles e)
      ambient oneEnd dim δ hyp (trivialA d) (trivialA e) (trivialPair d e (Ne.symm different))
      i (!(far d)) (!(far e)) (endpointSign d) (endpointSign e)
      (chosen d).1 (other d).1 (chosen e).1 (other e).1 atW.2 qA
      (by simpa only [Bool.not_not] using qFar d) (by simpa only [Bool.not_not] using qFar e) (off e)
    have incl : W e ⊆ W d := fun _ h => ⟨h.1, (smaller.1 ⟨h.1.1, h.2⟩).2⟩
    exact smaller.2 ((smallest.2 (mem_univ e) incl (nearIn d) :
      (poles d).endpoint (endpointSign d) ∈ W e).2)
  · have eq := mem_singleton_iff.mp atNeg
    have both : (poles e).endpoint (!(endpointSign e)) ∈ A.idealSide m i ∩ A.idealSide m (!i) :=
      ⟨eq ▸ atW.1.1, (other e).1⟩
    exact Set.disjoint_left.mp (P.disjoint_of_trivial_common_period (poles e) δ hyp (trivialA e))
      ((A.idealSide_properties P ambient dim δ hyp i).2.2 ▸ both)
      ((poles e).endpoint_mem_points (!(endpointSign e)))

/-- The nearest-candidate statement with all selected poles positive. -/
theorem exists_nearest_candidate_in_ideal_corner
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (P : AxisPoles m a) (Q : AxisPoles m b)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (meet : (A.trace ∩ B.trace).Nonempty)
    (i j : Bool) {p q : BoundaryAtOne} (poleP : p ∈ P.points) (pB : p ∈ B.idealSide m j)
    (poleQ : q ∈ Q.points) (qA : q ∈ A.idealSide m i)
    {I : Type} [Finite I] [Nonempty I] {period : I → G}
    (axes : ∀ d, LocallyShortestAxis v (period d)) (poles : ∀ d, AxisPoles m (period d))
    (trivialA : ∀ d (n k : ℤ), a ^ n = period d ^ k → a ^ n = 1)
    (trivialB : ∀ d (n k : ℤ), b ^ n = period d ^ k → b ^ n = 1)
    (trivialPair : ∀ d e, d ≠ e → ∀ n k : ℤ, period d ^ n = period e ^ k → period d ^ n = 1)
    (positive : ∀ d, (poles d).positive ∈ A.idealSide m i ∩ B.idealSide m j)
    (negative : ∀ d, (poles d).negative ∈ A.idealSide m (!i) ∩ B.idealSide m (!j)) :
    ∃ d : I, ∃ s : Bool,
      let W := (A.idealSide m i ∩ B.idealSide m j) ∩ (axes d).idealSide m s
      p ∈ W ∧ (poles d).positive ∈ W ∧ ∀ e : I, e ≠ d → Disjoint (poles e).points W := by
  obtain ⟨d, s, hp, chosen, _, exclude⟩ := exists_nearest_candidate_endpoint_in_ideal_corner
    A B P Q ambient oneEnd dim δ hyp trivialAB meet i j poleP pB poleQ qA
    axes poles trivialA trivialB trivialPair (fun _ => true) positive negative
  exact ⟨d, s, hp, chosen, exclude⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSide_piece_subset_of_candidate_pole
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSide_pieces_comparable
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_nearest_candidate_endpoint_in_ideal_corner
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_nearest_candidate_in_ideal_corner
