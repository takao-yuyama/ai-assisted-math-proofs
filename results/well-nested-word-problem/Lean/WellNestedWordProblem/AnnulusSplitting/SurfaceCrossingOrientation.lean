import WellNestedWordProblem.AnnulusSplitting.PreservingCrossing
import WellNestedWordProblem.AnnulusSplitting.CrossingOrientation
import WellNestedWordProblem.AnnulusSplitting.PeriodicIdealSides
import WellNestedWordProblem.AnnulusSplitting.ShortestAxes

/-! Orientation-preserving crossings in the surface-type case. -/

namespace WellNestedWordProblem.Classification

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSurfaceCrossingOrientation {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

/-- Scott–Swarup Lemma 8.5 in the surface-type case. In an
orientation-preserving crossing, either no positive power of the
translating element has two relative ends, or the element itself has
two relative ends and both its poles lie in a single equal-sign corner. -/
theorem relative_ends_and_poles_of_preserving_crossing [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ a : G, Function.Injective (fun n : ℤ => a ^ n) → ¬ ThreeRelativeEnds m a)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} (g : G) (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    (P : AxisPoles m a) (H : AxisPoles m g)
    (moveAB : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = B.idealSide m i)
    (trivialAB : ∀ n k : ℤ, a ^ n = (MulAut.conj g a) ^ k → a ^ n = 1)
    (meet : (A.trace ∩ B.trace).Nonempty) (s : Bool)
    (positiveAB : P.positive ∈ B.idealSide m (!s))
    (positiveBA : (P.translatedBy δ hyp g).positive ∈ A.idealSide m s) :
    (∀ x, boundaryAction m δ hyp g x = x → ∃ i : Bool, x ∈ A.idealSide m i ∩ B.idealSide m i) ∧
      ((∀ n : ℕ, 0 < n → ¬ Nontrivial (Schreier.graph m (g ^ n)).end) ∨
        Nontrivial (Schreier.graph m g).end ∧
          ∃ i : Bool, H.positive ∈ A.idealSide m i ∩ B.idealSide m i ∧
            H.negative ∈ A.idealSide m i ∩ B.idealSide m i) := by
  let Q := P.translatedBy δ hyp g
  have moved : boundaryAction m δ hyp g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have disjoint := P.disjoint_of_trivial_common_period Q δ hyp trivialAB
  have ambient := liftedGraph_preconnected v 1 m base loops
  refine ⟨fun x fixed => ?_, ?_⟩
  · exact (fixed_point_mem_equal_sign_ideal_corner A B P Q ambient dim δ hyp g moveAB moved disjoint fixed).1
  by_cases existsPower : ∃ n : ℕ, 0 < n ∧ Nontrivial (Schreier.graph m (g ^ n)).end
  · obtain ⟨n, positive, ends⟩ := existsPower
    let R := H.positivePower positive.ne'
    obtain ⟨C, _, _⟩ := exists_shortest_axis_of_two_relative_ends v m one base loops noThree R ends
    have oneEnd := identityCover_subsingleton_end v m one base loops
    have connected := liftedGraph_preconnected v (g ^ n) m base loops
    have connectedLower := liftedGraph_preconnected v g m base loops
    have few : ¬ ∃ f : Fin 3 → (liftedGraph v (g ^ n)).end, Function.Injective f :=
      fun three => noThree (g ^ n) R.live (three_relative_ends_of_liftedGraph v m (g ^ n) base loops three)
    have permutes := C.idealSides_translate_fix_or_swap_of_at_most_two_ends H positive.ne'
      ambient dim δ hyp connected few
    obtain ⟨sameCorner, preserves⟩ :=
      preserving_crossing_poles_share_corner_of_periodic_axis ambient oneEnd dim δ hyp
        g A B P H moveAB trivialAB meet s positiveAB positiveBA positive.ne' C permutes
    have apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points) := moved.symm ▸ disjoint
    have off : P.positive ∉ H.points :=
      Set.disjoint_left.mp (P.disjoint_of_disjoint_translate H δ hyp apart) (mem_insert _ _)
    have lower := C.nontrivial_end_of_preserved_ideal_sides H positive ambient dim δ hyp connected connectedLower
      few off preserves
    exact Or.inr ⟨(nontrivial_end_iff v g m base loops).mp lower, sameCorner⟩
  · exact Or.inl (fun n positive ends => existsPower ⟨n, positive, ends⟩)

set_option maxHeartbeats 1100000 in
/-- In a reversing crossing the translating element has no two-ended
cyclic cover of its own. If some positive power has two relative ends,
the original axis and its translate by the square are disjoint. -/
theorem reversing_crossing_relative_ends_and_square [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ a : G, Function.Injective (fun n : ℤ => a ^ n) → ¬ ThreeRelativeEnds m a)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} (g : G) (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    (P : AxisPoles m a) (H : AxisPoles m g)
    (moveAB : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = B.idealSide m i)
    (trivialAB : ∀ n k : ℤ, a ^ n = (MulAut.conj g a) ^ k → a ^ n = 1)
    (meet : (A.trace ∩ B.trace).Nonempty) (s : Bool)
    (positiveAB : P.positive ∈ B.idealSide m s)
    (positiveBA : (P.translatedBy δ hyp g).positive ∈ A.idealSide m s) :
    (¬ Nontrivial (Schreier.graph m g).end) ∧
      ((∃ n : ℕ, 0 < n ∧ Nontrivial (Schreier.graph m (g ^ n)).end) →
        Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace)) := by
  let α := boundaryAction m δ hyp
  let Q := P.translatedBy δ hyp g
  have moved : α g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have apartAB := P.disjoint_of_trivial_common_period Q δ hyp trivialAB
  have apartAH := P.disjoint_of_disjoint_translate H δ hyp (moved.symm ▸ apartAB)
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨i, pos, neg⟩ := poles_in_opposite_ideal_corners_of_reversing_crossing
    ambient oneEnd dim δ hyp g A B P H moveAB trivialAB meet s positiveAB positiveBA
  have apartReference {c : G} (R : AxisPoles m c) (hp : R.positive = H.positive) (hn : R.negative = H.negative) :
      Disjoint R.points P.points := by
    change Disjoint {R.positive, R.negative} P.points
    rw [hp, hn]
    exact apartAH.symm
  have meetsReference {c : G} (C : LocallyShortestAxis v c) (R : AxisPoles m c)
      (hp : R.positive = H.positive) (hn : R.negative = H.negative) : (C.trace ∩ A.trace).Nonempty := by
    have independent := P.trivial_common_period_of_disjoint R δ hyp (apartReference R hp hn).symm
    rw [inter_comm]
    exact A.traces_meet_of_poles_on_opposite_idealSides C P R ambient dim δ hyp independent i
      (hp.symm ▸ pos.1) (hn.symm ▸ neg.1)
  have noPreserve {c : G} (C : LocallyShortestAxis v c) (R : AxisPoles m c)
      (hp : R.positive = H.positive) (hn : R.negative = H.negative)
      (keep : ∀ j : Bool, α g '' C.idealSide m j = C.idealSide m j) : False := by
    have independent := R.trivial_common_period_of_disjoint P δ hyp (apartReference R hp hn)
    have slide := translated_poles_mem_attracting_side_of_preserves ambient oneEnd dim δ hyp
      C A R P g H keep independent (meetsReference C R hp hn) i pos.1
    rw [moved] at slide
    have reverse (n k : ℤ) (eq : (MulAut.conj g a) ^ n = a ^ k) : (MulAut.conj g a) ^ n = 1 :=
      eq.trans (trivialAB k n eq.symm)
    obtain ⟨j, positive, negative⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp reverse
      (inter_comm A.trace B.trace ▸ meet)
    have inQpos : Q.positive ∈ Q.points := mem_insert _ _
    have inQneg : Q.negative ∈ Q.points := mem_insert_of_mem _ (mem_singleton _)
    have eqPos := A.sign_unique_off_poles P ambient dim δ hyp (Set.disjoint_left.mp apartAB.symm inQpos)
      positive (slide inQpos)
    have eqNeg := A.sign_unique_off_poles P ambient dim δ hyp (Set.disjoint_left.mp apartAB.symm inQneg)
      negative (slide inQneg)
    exact (Bool.eq_not_self j).mp (eqPos.trans eqNeg.symm)
  refine ⟨fun ends => ?_, fun existsPower => ?_⟩
  · obtain ⟨C, p, positions⟩ := exists_shortest_axis_of_two_relative_ends v m one base loops noThree H ends
    apply noPreserve C H rfl rfl
    intro j
    change α g '' regionIdealBoundary v m (cutGeodesicSide v 1 C.positions j) =
      regionIdealBoundary v m (cutGeodesicSide v 1 C.positions j)
    rw [positions]
    simpa only [zpow_one] using regular_period_preserves_ideal_side v m δ hyp dim g
      (p.positions ∘ projectRegularCutEdge v g) 1 j
  · obtain ⟨n, positive, ends⟩ := existsPower
    let R := H.positivePower positive.ne'
    obtain ⟨C, _, _⟩ := exists_shortest_axis_of_two_relative_ends v m one base loops noThree R ends
    have few : ¬ ∃ f : Fin 3 → (liftedGraph v (g ^ n)).end, Function.Injective f :=
      fun three => noThree (g ^ n) R.live (three_relative_ends_of_liftedGraph v m (g ^ n) base loops three)
    have permutes := C.idealSides_translate_fix_or_swap_of_at_most_two_ends H positive.ne'
      ambient dim δ hyp (liftedGraph_preconnected v (g ^ n) m base loops) few
    have swap := permutes.resolve_left (noPreserve C R rfl rfl)
    have keepsSquare (j : Bool) : α (g ^ 2) '' C.idealSide m j = C.idealSide m j := by
      calc
        α (g ^ 2) '' C.idealSide m j = α g '' (α g '' C.idealSide m j) := by
          rw [pow_two, map_mul, Set.image_image]
          rfl
        _ = C.idealSide m j := by rw [swap j, swap (!j), Bool.not_not]
    let H₂ := H.positivePower (by decide : (2 : ℕ) ≠ 0)
    have independent := R.trivial_common_period_of_disjoint P δ hyp (apartReference R rfl rfl)
    have slide := translated_poles_mem_attracting_side_of_preserves ambient oneEnd dim δ hyp
      C A R P (g ^ 2) H₂ keepsSquare independent (meetsReference C R rfl rfl) i pos.1
    obtain ⟨E, trace, _⟩ := A.exists_deck_translate δ hyp dim (g ^ 2)
    let S := P.translatedBy δ hyp (g ^ 2)
    have movedSquare : S.points = α (g ^ 2) '' P.points := P.translatedBy_points δ hyp (g ^ 2)
    rw [← movedSquare] at slide
    have apartAE : Disjoint P.points S.points := movedSquare.symm ▸
      P.disjoint_positivePower_translate H δ hyp apartAH (by decide : (2 : ℕ) ≠ 0)
    have independentEA := S.trivial_common_period_of_disjoint P δ hyp apartAE.symm
    rw [← trace]
    apply Set.disjoint_left.mpr
    intro x onA onE
    obtain ⟨j, positive, negative⟩ := E.poles_on_opposite_idealSides S A P ambient oneEnd dim δ hyp independentEA
      ⟨x, onE, onA⟩
    have atPos : S.positive ∈ S.points := mem_insert _ _
    have atNeg : S.negative ∈ S.points := mem_insert_of_mem _ (mem_singleton _)
    have eqPos := A.sign_unique_off_poles P ambient dim δ hyp (Set.disjoint_left.mp apartAE.symm atPos)
      positive (slide atPos)
    have eqNeg := A.sign_unique_off_poles P ambient dim δ hyp (Set.disjoint_left.mp apartAE.symm atNeg)
      negative (slide atNeg)
    exact (Bool.eq_not_self j).mp (eqPos.trans eqNeg.symm)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.relative_ends_and_poles_of_preserving_crossing
#print axioms WellNestedWordProblem.Classification.reversing_crossing_relative_ends_and_square
