import WellNestedWordProblem.AnnulusSplitting.NearestTranslate
import WellNestedWordProblem.AnnulusSplitting.NormalizedCrossing
import WellNestedWordProblem.AnnulusSplitting.PeriodicCoverEnds

/-! Choose the noncrossing square of a normalized crossing translate,
with the side change along the middle axis required in §10. -/

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGoodCrossingTriple {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (wordDistance m) (1 : G)

private theorem normalized_crossing_has_poles {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {δ : ℕ} {hyp : Rips.FourPoint (wordDistance m) δ} {s : Bool}
    (N : NormalizedAxisCrossing A P δ hyp s) (tf : ∀ h : G, IsOfFinOrder h → h = 1) :
    Nonempty (AxisPoles m N.deck) := by
  apply P.nonempty_of_disjoint_translate δ hyp tf
  rw [← P.translatedBy_points]
  exact N.apart

set_option maxHeartbeats 1000000 in
private theorem square_poles_of_meeting {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {δ : ℕ} {hyp : Rips.FourPoint (wordDistance m) δ} {s : Bool}
    (N : NormalizedAxisCrossing A P δ hyp s) (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    [SimplyConnectedSpace (RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (meet : (A.trace ∩ N.squareTrace).Nonempty) :
    let E := P.translatedBy δ hyp (N.deck ^ 2)
    E.positive ∈ A.idealSide m s ∩ N.middle.idealSide m s ∧
      E.negative ∈ A.idealSide m (!s) ∩ N.middle.idealSide m (!s) ∧
      Disjoint P.points E.points ∧ Disjoint N.poles.points E.points := by
  let α := boundaryAction m δ hyp
  let E := P.translatedBy δ hyp (N.deck ^ 2)
  obtain ⟨H⟩ := normalized_crossing_has_poles N tf
  have first : Disjoint P.points (α N.deck '' P.points) := by
    rw [← P.translatedBy_points]
    exact N.apart
  have independent := P.disjoint_of_disjoint_translate H δ hyp first
  have apartAE : Disjoint P.points E.points := by
    rw [P.translatedBy_points]
    exact P.disjoint_positivePower_translate H δ hyp independent (by decide : (2 : ℕ) ≠ 0)
  have firstImage : α N.deck '' P.points = N.poles.points := (P.translatedBy_points δ hyp _).symm
  have secondImage : α N.deck '' N.poles.points = E.points := by
    rw [← firstImage, P.translatedBy_points, Set.image_image, pow_two, map_mul]
    rfl
  have apartBE := disjoint_image_of_injective (α N.deck).injective N.apart
  rw [firstImage, secondImage] at apartBE
  obtain ⟨C, traceC, _⟩ := A.exists_deck_translate δ hyp dim (N.deck ^ 2)
  have hit : (A.trace ∩ C.trace).Nonempty := traceC.symm ▸ meet
  obtain ⟨i, pos, neg⟩ := C.poles_on_opposite_idealSides E A P ambient oneEnd dim δ hyp
    (E.trivial_common_period_of_disjoint P δ hyp apartAE.symm) (inter_comm A.trace C.trace ▸ hit)
  have sign := A.sign_unique_off_poles P ambient dim δ hyp
    (Set.disjoint_left.mp apartAE.symm (mem_insert _ _)) pos N.square_positive
  have lift (j : Bool) {x : X} (hx : x ∈ A.idealSide m j) :
      α N.deck x ∈ N.middle.idealSide m j := by
    rw [← N.sides_eq j]
    exact mem_image_of_mem _ hx
  have liftPos : E.positive ∈ N.middle.idealSide m s := by
    change α (N.deck ^ 2) P.positive ∈ _
    rw [pow_two, map_mul, Homeomorph.mul_apply]
    exact lift s N.forward
  have liftNeg : E.negative ∈ N.middle.idealSide m (!s) := by
    change α (N.deck ^ 2) P.negative ∈ _
    rw [pow_two, map_mul, Homeomorph.mul_apply]
    exact lift (!s) (N.negative ambient oneEnd dim)
  exact ⟨⟨N.square_positive, liftPos⟩, ⟨sign ▸ neg, liftNeg⟩,
    apartAE, apartBE⟩

/-- A normalized reversing crossing has disjoint reference and square traces. -/
theorem normalized_reversing_square_disjoint {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {δ : ℕ} {hyp : Rips.FourPoint (wordDistance m) δ} {s : Bool}
    (N : NormalizedAxisCrossing A P δ hyp s) (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (back : P.positive ∈ N.middle.idealSide m s) :
    Disjoint A.trace N.squareTrace := by
  obtain ⟨H⟩ := normalized_crossing_has_poles N tf
  have apart : Disjoint P.points (boundaryAction m δ hyp N.deck '' P.points) := by
    rw [← P.translatedBy_points]
    exact N.apart
  exact (square_disjoint_and_relative_ends_of_reversing_crossing one base loops noThree dim δ hyp
    A P H apart (N.trace_eq ▸ N.meets) s N.forward (N.backward_of_middle_side back)).1

set_option maxHeartbeats 3000000 in
/-- A crossing by an independent translate admits a normalized
crossing with disjoint second translate. The selected positive pole
changes sides at the preceding power of the middle period. -/
theorem exists_good_normalized_crossing_square [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {g : G} (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ (s : Bool) (N : NormalizedAxisCrossing A P δ hyp s), Disjoint A.trace N.squareTrace := by
  classical
  let α := boundaryAction m δ hyp
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨B, trace, sides⟩ := A.exists_deck_translate δ hyp dim g
  let Q := P.translatedBy δ hyp g
  have apartAB : Disjoint P.points Q.points := (P.translatedBy_points δ hyp g).symm ▸ apart
  have hit : (A.trace ∩ B.trace).Nonempty := trace.symm ▸ first
  obtain ⟨s, forward, _⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp
    (Q.trivial_common_period_of_disjoint P δ hyp apartAB.symm) (inter_comm A.trace B.trace ▸ hit)
  obtain ⟨N, _, _, _⟩ := exists_normalized_axis_crossing A B P ambient oneEnd dim δ hyp positions
    trace sides apartAB hit s forward
  by_cases good : Disjoint A.trace N.squareTrace
  · exact ⟨s, N, good⟩
  by_cases reverse : P.positive ∈ N.middle.idealSide m s
  · exact ⟨s, N, normalized_reversing_square_disjoint N tf one base loops noThree dim reverse⟩
  have referenceSide (M : NormalizedAxisCrossing A P δ hyp s)
      (off : P.positive ∉ M.middle.idealSide m s) : P.positive ∈ M.middle.idealSide m (!s) := by
    have cover : P.positive ∈ M.middle.idealSide m s ∪ M.middle.idealSide m (!s) :=
      (M.middle.idealSide_properties M.poles ambient dim δ hyp s).2.1.symm ▸ mem_univ _
    exact cover.resolve_left off
  have pB := referenceSide N reverse
  have qA := N.negative ambient oneEnd dim
  let eligible : Set G := {d |
    (P.translatedBy δ hyp d).negative ∈ A.idealSide m (!s) ∩ N.middle.idealSide m (!s) ∧
      (P.translatedBy δ hyp d).positive ∈ A.idealSide m s ∩ N.middle.idealSide m s ∧
      Disjoint P.points (P.translatedBy δ hyp d).points ∧
      Disjoint N.poles.points (P.translatedBy δ hyp d).points}
  have seed := square_poles_of_meeting N tf ambient oneEnd dim (Set.not_disjoint_iff.mp good)
  have available : eligible.Nonempty := ⟨N.deck ^ 2, seed.2.1, seed.1, seed.2.2⟩
  obtain ⟨d, hd, E, side, traceE, sidesE, poleP, _, poleQ, excludes⟩ :=
    exists_nearest_translated_axis_in_ideal_corner A N.middle A P N.poles P
      ambient oneEnd dim δ hyp N.apart N.meets (!s) (!s) (mem_insert _ _) pB
      (mem_insert_of_mem _ (mem_singleton _)) qA eligible available (fun _ => false)
      (fun _ hd => hd.1) (fun _ hd => by simpa only [Bool.not_false, Bool.not_not, AxisPoles.endpoint] using hd.2.1)
      (fun _ hd => hd.2.2.1) (fun _ hd => hd.2.2.2)
  let R := P.translatedBy δ hyp d
  have hitE := A.traces_meet_of_poles_on_opposite_idealSides E P R ambient dim δ hyp
    (P.trivial_common_period_of_disjoint R δ hyp hd.2.2.1) s hd.2.1.1 hd.1.1
  obtain ⟨M, middleSides, samePos, sameNeg⟩ := exists_normalized_axis_crossing A E P
    ambient oneEnd dim δ hyp positions traceE sidesE hd.2.2.1 hitE s hd.2.1.1
  by_cases done : Disjoint A.trace M.squareTrace
  · exact ⟨s, M, done⟩
  by_cases revM : P.positive ∈ M.middle.idealSide m s
  · exact ⟨s, M, normalized_reversing_square_disjoint M tf one base loops noThree dim revM⟩
  have pE := referenceSide M revM
  have samePair : M.poles.points = R.points := by
    change ({M.poles.positive, M.poles.negative} : Set X) = {R.positive, R.negative}
    rw [samePos, sameNeg]
  have noCommonBM := N.poles.trivial_common_period_of_disjoint M.poles δ hyp (samePair.symm ▸ hd.2.2.2)
  have nearPos : M.poles.positive ∈ N.middle.idealSide m s := samePos.symm ▸ hd.2.1.2
  have nearNeg : M.poles.negative ∈ N.middle.idealSide m (!s) := sameNeg.symm ▸ hd.1.2
  have negN := N.negative ambient oneEnd dim
  have negM := M.negative ambient oneEnd dim
  have pAway := Set.disjoint_left.mp M.apart (show P.positive ∈ P.points from mem_insert _ _)
  have nAway := Set.disjoint_left.mp M.apart (show P.negative ∈ P.points from
    mem_insert_of_mem _ (mem_singleton _))
  have positivePart := (A.idealSide_piece_subset_of_candidate_pole N.middle M.middle P N.poles M.poles
    ambient oneEnd dim δ hyp N.trivial_common_period M.trivial_common_period noCommonBM s s s
    N.forward negN M.forward negM nearPos
    (A.poles_subset_idealSide P ambient dim δ hyp s (mem_insert _ _)) pB pE pAway).1
  have negativePart := (A.idealSide_piece_subset_of_selected_pole N.middle M.middle P N.poles M.poles
    ambient oneEnd dim δ hyp N.trivial_common_period M.trivial_common_period noCommonBM (!s) (!s) (!s) false false
    negN (by simpa only [Bool.not_false, Bool.not_not, AxisPoles.endpoint] using N.forward)
    negM (by simpa only [Bool.not_false, Bool.not_not, AxisPoles.endpoint] using M.forward) nearNeg
    (A.poles_subset_idealSide P ambient dim δ hyp (!s) (mem_insert_of_mem _ (mem_singleton _)))
    (by simpa only [Bool.not_not] using N.reference_negative ambient oneEnd dim pB)
    (by simpa only [Bool.not_not] using M.reference_negative ambient oneEnd dim pE) nAway).1
  let W := (A.idealSide m (!s) ∩ N.middle.idealSide m (!s)) ∩ E.idealSide m side
  have chosenSide : side = !s := M.middle.sign_unique_off_poles M.poles ambient dim δ hyp pAway
    (by rw [middleSides]; exact poleP.2) pE
  let S := P.translatedBy δ hyp (M.deck ^ 2)
  have conditions := square_poles_of_meeting M tf ambient oneEnd dim (Set.not_disjoint_iff.mp done)
  have posS := positivePart conditions.1
  have negS := negativePart conditions.2.1
  have negW : S.negative ∈ W := ⟨negS, by rw [chosenSide, ← middleSides]; exact conditions.2.1.2⟩
  have differentB : N.poles.points ≠ S.points := by
    intro equal
    have hitQ : S.negative ∈ N.poles.points := equal.symm ▸ mem_insert_of_mem _ (mem_singleton _)
    rcases hitQ with h | h
    · change S.negative = N.poles.positive at h
      exact (Bool.eq_not_self s).mp (A.sign_unique_off_poles P ambient dim δ hyp
        (Set.disjoint_left.mp N.apart.symm (mem_insert _ _)) N.forward (h ▸ negS.1))
    · exact poleQ ((mem_singleton_iff.mp h) ▸ negW)
  have apartBS := P.disjoint_translatedBy_of_ne δ hyp N.deck (M.deck ^ 2) differentB
  have member : M.deck ^ 2 ∈ eligible := ⟨negS, posS, conditions.2.2.1, apartBS⟩
  have differentE : S.points ≠ R.points := by
    intro equal
    have hitM : S.negative ∈ M.poles.points :=
      samePair.symm ▸ equal ▸ mem_insert_of_mem _ (mem_singleton _)
    exact Set.disjoint_left.mp conditions.2.2.2 hitM (mem_insert_of_mem _ (mem_singleton _))
  exact (Set.disjoint_left.mp (excludes _ member differentE)
    (show S.negative ∈ S.points from mem_insert_of_mem _ (mem_singleton _)) negW).elim

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.exists_good_normalized_crossing_square
