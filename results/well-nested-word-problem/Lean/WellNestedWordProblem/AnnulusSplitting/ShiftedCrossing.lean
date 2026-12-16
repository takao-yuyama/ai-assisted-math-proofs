import WellNestedWordProblem.AnnulusSplitting.AxisSides
import WellNestedWordProblem.AnnulusSplitting.ConjugateAxis
import WellNestedWordProblem.AnnulusSplitting.TransportedPoles

/-! For crossing shortest axes, translating the second by the period
of the first puts both translated poles on its attracting side. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusShiftedCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
variable {a b c : G}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 2000000 in
/-- Compare the attracting side with a translated second axis, given
the transported signs and poles in its conjugate cover. -/
theorem translated_poles_mem_attracting_side_of_three_axes [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (C : LocallyShortestAxis v c)
    (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    (g : G) (Pg : AxisPoles m g) (polesEq : Pg.points = P.points)
    (stable : ∀ i, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m i)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (trivialBC : ∀ i j : ℤ, b ^ i = c ^ j → b ^ i = 1)
    (meet : (A.trace ∩ B.trace).Nonempty)
    (translates : ∀ i, boundaryAction m δ hyp g '' B.idealSide m i = C.idealSide m i)
    (posEq : R.positive = boundaryAction m δ hyp g Q.positive)
    (negEq : R.negative = boundaryAction m δ hyp g Q.negative)
    (j : Bool) (positiveOnB : Pg.positive ∈ B.idealSide m j) :
    R.positive ∈ B.idealSide m j ∧ R.negative ∈ B.idealSide m j := by
  let α := boundaryAction m δ hyp
  have disjAB := P.disjoint_of_trivial_common_period Q δ hyp trivialAB
  have disjAC := P.disjoint_of_trivial_common_period R δ hyp trivialAC
  have reverseAB (i k : ℤ) (same : b ^ i = a ^ k) : b ^ i = 1 := same.trans (trivialAB k i same.symm)
  have meetBA : (B.trace ∩ A.trace).Nonempty := inter_comm A.trace B.trace ▸ meet
  obtain ⟨i, qPosA, qNegA⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp reverseAB meetBA
  have rPosA : R.positive ∈ A.idealSide m i := by
    rw [posEq, ← stable i]
    exact mem_image_of_mem _ qPosA
  have rNegA : R.negative ∈ A.idealSide m (!i) := by
    rw [negEq, ← stable (!i)]
    exact mem_image_of_mem _ qNegA
  have fixed : α g Pg.positive = Pg.positive :=
    fixed_shadow m δ hyp Pg.positive (metricGroup_injective_zpowers Pg.live) Pg.along_metric
  have positiveOnC : Pg.positive ∈ C.idealSide m j := by
    rw [← translates j, ← fixed]
    exact mem_image_of_mem _ positiveOnB
  have posInP : Pg.positive ∈ P.points := polesEq ▸ (show Pg.positive ∈ Pg.points from mem_insert _ _)
  have negInP : Pg.negative ∈ P.points :=
    polesEq ▸ (show Pg.negative ∈ Pg.points from mem_insert_of_mem _ (mem_singleton _))
  have outsideB : Pg.positive ∉ Q.points := fun h => Set.disjoint_left.mp disjAB posInP h
  have outsideC : Pg.positive ∉ R.points := fun h => Set.disjoint_left.mp disjAC posInP h
  have jDifferent : j ≠ !j := by cases j <;> decide
  have iDifferent : i ≠ !i := by cases i <;> decide
  have rejects : Pg.positive ∉ B.idealSide m (!j) :=
    fun h => jDifferent (B.sign_unique_off_poles Q ambient dim δ hyp outsideB positiveOnB h)
  have rPosOff : R.positive ∉ A.idealSide m (!i) := by
    intro h
    have outside : R.positive ∉ P.points := fun belongs =>
      Set.disjoint_left.mp disjAC belongs (mem_insert _ _)
    exact iDifferent (A.sign_unique_off_poles P ambient dim δ hyp outside rPosA h)
  have rNegOff : R.negative ∉ A.idealSide m i := by
    intro h
    have outside : R.negative ∉ P.points := fun belongs =>
      Set.disjoint_left.mp disjAC belongs (mem_insert_of_mem _ (mem_singleton _))
    exact iDifferent (A.sign_unique_off_poles P ambient dim δ hyp outside h rNegA)
  have nonrepelling {w : BoundaryAtOne} (inQ : w ∈ Q.points) : w ≠ Pg.negative := fun eq =>
    Set.disjoint_left.mp disjAB negInP (show Pg.negative ∈ Q.points from eq ▸ inQ)
  have coverB := (B.idealSide_properties Q ambient dim δ hyp j).2.1
  have coverB' : B.idealSide m (!j) ∪ B.idealSide m j = univ := (union_comm _ _).trans coverB
  have otherSide {x : BoundaryAtOne} (out : x ∉ B.idealSide m j) : x ∈ B.idealSide m (!j) := by
    have cover : x ∈ B.idealSide m j ∪ B.idealSide m (!j) := coverB.symm ▸ mem_univ _
    exact cover.resolve_left out
  have closedB := (B.idealSide_properties Q ambient dim δ hyp (!j)).1
  have corners := A.opposite_idealCorners_third_sides P B C Q R ambient oneEnd dim δ hyp
    trivialAB trivialAC trivialBC meet
  have mixed_impossible (s k : Bool) (included : A.idealSide m s ∩ B.idealSide m j ⊆ C.idealSide m k)
      (offPos : R.positive ∉ A.idealSide m s ∩ B.idealSide m j)
      (offNeg : R.negative ∉ A.idealSide m s ∩ B.idealSide m j)
      {x : BoundaryAtOne} (inQ : x ∈ Q.points) (xAs : x ∈ A.idealSide m s) : False := by
    have pInA := A.poles_subset_idealSide P ambient dim δ hyp s posInP
    have eq := C.sign_unique_off_poles R ambient dim δ hyp outsideC (included ⟨pInA, positiveOnB⟩) positiveOnC
    rw [eq] at included
    have shared : C.idealSide m (!j) ∩ C.idealSide m j = R.points :=
      (inter_comm _ _).trans (C.idealSide_properties R ambient dim δ hyp j).2.2
    have apart : Disjoint (A.idealSide m s ∩ B.idealSide m j) (C.idealSide m (!j) ∩ C.idealSide m j) := by
      rw [shared, Set.disjoint_left]
      intro z hz pole
      rcases pole with rfl | atNeg
      · exact offPos hz
      · exact offNeg ((mem_singleton_iff.mp atNeg) ▸ hz)
    have xB := B.poles_subset_idealSide Q ambient dim δ hyp (!j) inQ
    have must := attracting_pole_mem_corner_of_translated_sides m δ hyp (metricGroup_injective_zpowers Pg.live)
      Pg.along_metric Pg.against_metric (A.idealSide_properties P ambient dim δ hyp s).1
      closedB coverB' (stable s) (translates (!j)) included apart ⟨xAs, xB⟩ (nonrepelling inQ)
    exact rejects must.2
  by_cases rPos : R.positive ∈ B.idealSide m j
  · by_cases rNeg : R.negative ∈ B.idealSide m j
    · exact ⟨rPos, rNeg⟩
    · have atPos : R.positive ∈ A.idealSide m i ∩ B.idealSide m (!(!j)) := by
        simpa only [Bool.not_not] using (show R.positive ∈ A.idealSide m i ∩ B.idealSide m j from ⟨rPosA, rPos⟩)
      obtain ⟨k, _, right⟩ := corners i (!j) atPos ⟨rNegA, otherSide rNeg⟩
      rw [Bool.not_not] at right
      exact (mixed_impossible (!i) (!k) right (fun h => rPosOff h.1) (fun h => rNeg h.2)
        (mem_insert_of_mem _ (mem_singleton Q.negative)) qNegA).elim
  · by_cases rNeg : R.negative ∈ B.idealSide m j
    · obtain ⟨k, left, _⟩ := corners i j ⟨rPosA, otherSide rPos⟩ ⟨rNegA, rNeg⟩
      exact (mixed_impossible i k left (fun h => rPos h.2) (fun h => rNegOff h.1)
        (mem_insert Q.positive _) qPosA).elim
    · have nested := B.nested_idealSides_of_two_poles_in_same_side Q C R ambient oneEnd dim δ hyp trivialBC j j
        (otherSide rPos) (otherSide rNeg) positiveOnB positiveOnC outsideC
      have forward : MapsTo (α g) (B.idealSide m (!j)) (B.idealSide m (!j)) :=
        fun _ hz => nested.2 (translates (!j) ▸ mem_image_of_mem _ hz)
      have inQ : Q.positive ∈ Q.points := mem_insert _ _
      have must := attracting_pole_mem_closed_forward_invariant m δ hyp (metricGroup_injective_zpowers Pg.live)
        Pg.along_metric Pg.against_metric closedB forward
        (B.poles_subset_idealSide Q ambient dim δ hyp (!j) inQ) (nonrepelling inQ)
      exact (rejects must).elim

namespace AxisPoles

/-- Translation gives the signed poles of the conjugate generator. -/
def translatedBy (P : AxisPoles m a) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (g : G) :
    AxisPoles m (MulAut.conj g a) := by
  let α := boundaryAction m δ hyp
  let h := MulAut.conj g a
  have live : Function.Injective (fun n : ℤ => h ^ n) := by
    intro i j same
    apply P.live
    apply (MulAut.conj g).injective
    simpa only [map_zpow] using same
  refine ⟨α g P.positive, α g P.negative, live, ?_, ?_⟩
  · have along := shadow_conjugate_of_boundaryAction m δ hyp g (metricGroup_injective_zpowers P.live) P.along_metric
    change Shadows m (repr (α g P.positive)) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => h ^ n) at along
    rwa [metricGroup_npowers] at along
  · have inverseLive : Function.Injective (fun n : ℤ => a⁻¹ ^ n) := by
      intro i j same
      exact P.live (by simpa using same)
    have against := shadow_conjugate_of_boundaryAction m δ hyp g (metricGroup_injective_zpowers inverseLive)
      P.against_metric
    rw [map_inv] at against
    change Shadows m (repr (α g P.negative)) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => h⁻¹ ^ n) at against
    rwa [metricGroup_npowers] at against

theorem translatedBy_points (P : AxisPoles m a) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (g : G) :
    (P.translatedBy δ hyp g).points = boundaryAction m δ hyp g '' P.points := by
  rw [Set.image_pair]
  rfl

theorem trivial_common_period_of_disjoint (P : AxisPoles m a) (Q : AxisPoles m b)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points Q.points) :
    ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1 := by
  have agrees : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have proof := Geometry.RayBoundary.trivial_common_period_of_disjoint_poles m δ hyp
    (metricGroup_injective_zpowers P.live) (metricGroup_injective_zpowers Q.live)
    P.along_metric Q.along_metric Q.against_metric apart
  exact (congrArg (fun inst : Group G => letI := inst; ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) agrees).mp proof

/-- A positive power of the period has the same signed poles. -/
def positivePower (P : AxisPoles m a) {n : ℕ} (hn : n ≠ 0) : AxisPoles m (a ^ n) := by
  refine ⟨P.positive, P.negative, ?_, ?_, ?_⟩
  · intro i j equal
    have same : a ^ ((n : ℤ) * i) = a ^ ((n : ℤ) * j) := by
      simpa only [zpow_mul, zpow_natCast] using equal
    exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0) (P.live same)
  · obtain ⟨B, close⟩ := P.along
    exact ⟨B, fun k => by simpa only [pow_mul] using close (n * k)⟩
  · obtain ⟨B, close⟩ := P.against
    exact ⟨B, fun k => by simpa only [pow_mul, inv_pow] using close (n * k)⟩

theorem period_fixes (P : AxisPoles m a) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {x : BoundaryAtOne} (atPole : x ∈ P.points) : boundaryAction m δ hyp a x = x := by
  let α := boundaryAction m δ hyp
  rcases atPole with rfl | atNegative
  · exact fixed_shadow m δ hyp P.positive (metricGroup_injective_zpowers P.live) P.along_metric
  · rw [mem_singleton_iff.mp atNegative]
    have inverseLive : Function.Injective (fun n : ℤ => a⁻¹ ^ n) := by
      intro i j same
      exact P.live (by simpa using same)
    have negFixInv : α a⁻¹ P.negative = P.negative :=
      fixed_shadow m δ hyp P.negative (metricGroup_injective_zpowers inverseLive) P.against_metric
    have undo : α a (α a⁻¹ P.negative) = P.negative := by
      rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    exact (congrArg (α a : BoundaryAtOne → BoundaryAtOne) negFixInv.symm).trans undo

theorem disjoint_of_disjoint_translate (P : AxisPoles m a) (Q : AxisPoles m b)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points (boundaryAction m δ hyp b '' P.points)) : Disjoint P.points Q.points := by
  apply Set.disjoint_left.mpr
  intro x hP hQ
  exact Set.disjoint_left.mp apart hP ⟨x, hP, Q.period_fixes δ hyp hQ⟩

/-- An infinite-order element with poles outside an axis pole pair
keeps that pair disjoint from all its positive iterates. -/
theorem disjoint_positivePower_translate (P : AxisPoles m a) (Q : AxisPoles m b)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points Q.points) {n : ℕ} (hn : n ≠ 0) :
    Disjoint P.points (boundaryAction m δ hyp (b ^ n) '' P.points) := by
  let power := Q.positivePower hn
  have disjoint := pole_pair_disjoint_translate_by_independent_period m δ hyp
    (metricGroup_injective_zpowers power.live) (metricGroup_injective_zpowers P.live)
    power.along_metric power.against_metric P.along_metric P.against_metric apart.symm
  exact disjoint.symm

end AxisPoles

/-- A deck translate has a locally shortest realization in the conjugate
cyclic cover with the transported vertex shore, trace, and signed sides. -/
theorem LocallyShortestAxis.exists_deck_translate_with_shore (A : LocallyShortestAxis v a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (g : G) :
    ∃ B : LocallyShortestAxis v (MulAut.conj g a),
      regularCutSide v (MulAut.conj g a) B.shore = translateVertex g⁻¹ ⁻¹' regularCutSide v a A.shore ∧
      B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace ∧
      ∀ s : Bool, boundaryAction m δ hyp g '' A.idealSide m s = B.idealSide m s := by
  let α := boundaryAction m δ hyp
  have undoConj (z : G) : MulAut.conj g⁻¹ (MulAut.conj g z) = z := by
    change g⁻¹ * (g * z * g⁻¹) * (g⁻¹)⁻¹ = z
    group
  have conjugate : (MulAut.conj g⁻¹).symm a = MulAut.conj g a := by
    apply (MulAut.conj g⁻¹).injective
    rw [(MulAut.conj g⁻¹).apply_symm_apply, undoConj a]
  have cut := exists_finiteCut_conjugate_deckPullback v a g⁻¹ A.finiteCut
  dsimp only at cut
  rw [conjugate] at cut
  obtain ⟨U, finite, shore⟩ := cut
  obtain ⟨positions, ⟨edge⟩, connected, shortest, trace, sides⟩ :=
    exists_locallyShortest_regularCut_deckPullback_of_shore v m δ hyp dim a g⁻¹ A.edge A.positions
      A.connected A.minimum shore
  let B : LocallyShortestAxis v (MulAut.conj g a) := ⟨U, finite, edge, positions, connected, shortest⟩
  refine ⟨B, shore, trace, fun s => ?_⟩
  have comp : (α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g⁻¹ : BoundaryAtOne → BoundaryAtOne) = id := by
    funext z
    change α g (α g⁻¹ z) = z
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have eq : α g⁻¹ '' B.idealSide m s = A.idealSide m s := sides s
  rw [← eq, Set.image_image]
  change ((α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g⁻¹ : BoundaryAtOne → BoundaryAtOne)) '' B.idealSide m s =
    B.idealSide m s
  rw [comp, Set.image_id]

/-- A deck translate has a locally shortest realization with the
transported trace and signed ideal sides. -/
theorem LocallyShortestAxis.exists_deck_translate (A : LocallyShortestAxis v a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (g : G) :
    ∃ B : LocallyShortestAxis v (MulAut.conj g a),
      B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace ∧
      ∀ s : Bool, boundaryAction m δ hyp g '' A.idealSide m s = B.idealSide m s := by
  obtain ⟨B, _, trace, sides⟩ := A.exists_deck_translate_with_shore δ hyp dim g
  exact ⟨B, trace, sides⟩

set_option maxHeartbeats 2000000 in
/-- For crossing shortest axes with independent periods, an infinite-order
deck transformation preserving the first axis's ideal sides translates
both poles of the second onto the side containing its attracting pole. -/
theorem translated_poles_mem_attracting_side_of_preserves [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (P : AxisPoles m a) (Q : AxisPoles m b)
    (g : G) (Pg : AxisPoles m g) (stable : ∀ i, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m i)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (meet : (A.trace ∩ B.trace).Nonempty)
    (j : Bool) (positiveOnB : Pg.positive ∈ B.idealSide m j) :
    boundaryAction m δ hyp g '' Q.points ⊆ B.idealSide m j := by
  let α := boundaryAction m δ hyp
  have disjointAB := P.disjoint_of_trivial_common_period Q δ hyp trivialAB
  have pOutside : P.positive ∉ Q.points :=
    fun h => Set.disjoint_left.mp disjointAB (mem_insert _ _) h
  have distinct : P.positive ≠ P.negative := by
    intro same
    obtain ⟨i, pOnB, qOnB⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp trivialAB meet
    have opposite := B.sign_unique_off_poles Q ambient dim δ hyp pOutside pOnB (same.symm ▸ qOnB)
    cases i <;> simp at opposite
  have polesAsIntersection : A.idealSide m false ∩ A.idealSide m true = P.points :=
    (A.idealSide_properties P ambient dim δ hyp false).2.2
  have mapsPair : MapsTo (α g) P.points P.points := by
    intro y h
    have both : y ∈ A.idealSide m false ∩ A.idealSide m true := polesAsIntersection.symm ▸ h
    exact polesAsIntersection ▸
      (show α g y ∈ A.idealSide m false ∩ A.idealSide m true from
        ⟨stable false ▸ mem_image_of_mem _ both.1, stable true ▸ mem_image_of_mem _ both.2⟩)
  have polesEq : P.points = Pg.points :=
    invariant_pair_eq_poles m δ hyp (metricGroup_injective_zpowers Pg.live) Pg.along_metric Pg.against_metric distinct mapsPair
  obtain ⟨C, _, translates⟩ := B.exists_deck_translate δ hyp dim g
  let R := Q.translatedBy δ hyp g
  have disjointGB : Disjoint Pg.points Q.points := polesEq ▸ disjointAB
  have disjointBC : Disjoint Q.points R.points := by
    rw [AxisPoles.translatedBy_points]
    exact (pole_pair_disjoint_translate_by_independent_period m δ hyp
      (metricGroup_injective_zpowers Pg.live) (metricGroup_injective_zpowers Q.live)
      Pg.along_metric Pg.against_metric Q.along_metric Q.against_metric disjointGB).symm
  have trivialBC := Q.trivial_common_period_of_disjoint R δ hyp disjointBC
  have posFix : α g Pg.positive = Pg.positive :=
    Pg.period_fixes δ hyp (mem_insert _ _)
  have negFix : α g Pg.negative = Pg.negative :=
    Pg.period_fixes δ hyp (mem_insert_of_mem _ (mem_singleton _))
  have invariant : α g '' P.points = P.points := by
    rw [polesEq]
    simp only [AxisPoles.points, Set.image_pair, posFix, negFix]
  have disjointAC : Disjoint P.points R.points := by
    rw [← invariant, AxisPoles.translatedBy_points, Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, equal⟩
    exact Set.disjoint_left.mp disjointAB hu ((α g).injective equal ▸ hw)
  have trivialAC := P.trivial_common_period_of_disjoint R δ hyp disjointAC
  have poles := translated_poles_mem_attracting_side_of_three_axes ambient oneEnd dim δ hyp
    A B C P Q R g Pg polesEq.symm stable trivialAB trivialAC trivialBC meet translates rfl rfl j positiveOnB
  change α g '' Q.points ⊆ B.idealSide m j
  rw [← AxisPoles.translatedBy_points]
  intro w atW
  rcases atW with rfl | h
  · exact poles.1
  · exact (mem_singleton_iff.mp h).symm ▸ poles.2

/-- In particular, translation by the defining period of the first axis
has the attracting-side conclusion. -/
theorem translated_poles_mem_attracting_side [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (P : AxisPoles m a) (Q : AxisPoles m b)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (meet : (A.trace ∩ B.trace).Nonempty)
    (j : Bool) (positiveOnB : P.positive ∈ B.idealSide m j) :
    boundaryAction m δ hyp a '' Q.points ⊆ B.idealSide m j :=
  translated_poles_mem_attracting_side_of_preserves ambient oneEnd dim δ hyp A B P Q a P
    (fun s => by simpa only [zpow_one] using regular_period_preserves_ideal_side v m δ hyp dim a A.positions 1 s)
    trivialAB meet j positiveOnB

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.translated_poles_mem_attracting_side_of_three_axes
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.translated_poles_mem_attracting_side_of_preserves
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.translated_poles_mem_attracting_side
