import WellNestedWordProblem.AnnulusSplitting.NormalizedContactMinimum
import WellNestedWordProblem.AnnulusSplitting.OppositeSquareTranslates
import WellNestedWordProblem.AnnulusSplitting.CommensurableTranslate

/-! The exchanged cut of a one-sided pattern determines the action on
the ideal sides of a shortest square axis. A crossing can then be made
reversing by using the odd deck transformation at the reference axis. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSquareAxisOrientation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

/-- In a square cover with at most two ends, a finite cut exchanged by
the odd deck transformation forces an exchange of the ideal sides of
every locally shortest axis in that cover. -/
theorem LocallyShortestAxis.idealSides_swap_of_exchanged_square_cut
    {g : G} (A : LocallyShortestAxis v (g ^ 2)) (P : AxisPoles m (g ^ 2))
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (joined : (liftedGraph v (g ^ 2)).Preconnected)
    (few : ¬ ∃ f : Fin 3 → (liftedGraph v (g ^ 2)).end, Function.Injective f)
    {U : Set (V × Geometry.Schreier.Vertex (g ^ 2))} (cut : FiniteCut (liftedGraph v (g ^ 2)) U)
    (swap : powerDeckVertex (V := V) g 2 ⁻¹' U = Uᶜ) :
    ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m (!i) := by
  let _ := graphLocallyFinite v (g ^ 2)
  let deck := powerDeckVertex (V := V) g 2
  have difference : FiniteDifference (deck ⁻¹' A.shore) A.shoreᶜ := by
    rcases A.finiteCut.same_or_complement joined few cut with same | other
    · have moves := same.preimage deck.injective
      change FiniteDifference (deck ⁻¹' A.shore) (deck ⁻¹' U) at moves
      rw [swap] at moves
      exact moves.trans same.compl.symm
    · have moves := other.preimage deck.injective
      change FiniteDifference (deck ⁻¹' A.shore) (deck ⁻¹' Uᶜ) at moves
      rw [preimage_compl, swap, compl_compl] at moves
      exact moves.trans (by simpa only [compl_compl] using other.compl.symm)
  obtain ⟨B, shore, moved⟩ := A.exists_powerDeck_pullback dim δ hyp
  have differenceB : FiniteDifference B.shore A.shoreᶜ := by
    rw [shore]
    exact difference
  have other (i : Bool) : FiniteDifference (cutVertexSide (g ^ 2) B.shore i)
      (cutVertexSide (g ^ 2) A.shore (!i)) := by
    cases i
    · change FiniteDifference B.shoreᶜ A.shore
      simpa only [compl_compl] using differenceB.compl
    · exact differenceB
  intro i
  have sides := moved (!i)
  rw [B.idealSide_eq_of_finiteDifference A P ambient dim δ hyp (!i) (!(!i)) (other (!i))] at sides
  simpa only [Bool.not_not] using sides

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSquareAxisOrientation {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "X" => Boundary (wordDistance m) (1 : G)

/-- The generator of a one-sided pattern exchanges the ideal sides of
the shortest square axis associated to its global minimum. -/
theorem idealSides_swap_of_minimal_oneSidedPattern
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    (A : LocallyShortestAxis v (M.period ^ 2)) (P : AxisPoles m (M.period ^ 2)) :
    ∀ i : Bool, boundaryAction m δ hyp M.period '' A.idealSide m i = A.idealSide m (!i) := by
  let _ := identityCover_simplyConnected v
  let _ : Infinite A.shore := A.finiteCut.leftInfinite.to_subtype
  let _ : Infinite (V × Schreier.Vertex (M.period ^ 2)) :=
    Infinite.of_injective (fun x : A.shore => x.val) Subtype.val_injective
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨C⟩ := nonempty_squarePatternCut_of_noncoorientable ambient (u, Schreier.vertex 1 1)
    M.pattern M.noncoorientable M.edge_injective
  have few : ¬ ∃ f : Fin 3 → (liftedGraph v (M.period ^ 2)).end, Function.Injective f :=
    fun three => noThree _ P.live (three_relative_ends_of_liftedGraph v m _ base loops three)
  exact A.idealSides_swap_of_exchanged_square_cut P ambient dim δ hyp
    (liftedGraph_preconnected v _ m base loops) few C.finiteCut C.swaps

set_option maxHeartbeats 2200000 in
/-- An independent intersection can be made into a good reversing
crossing when a deck element fixes the reference poles and exchanges
its two ideal sides. -/
theorem exists_good_reversing_crossing_of_swapped_sides
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {g : G} (fixes : ∀ x ∈ P.points, boundaryAction m δ hyp g x = x)
    (swaps : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m (!i))
    {h : G} (apart : Disjoint P.points (boundaryAction m δ hyp h '' P.points))
    (first : (A.trace ∩ v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ (s : Bool) (N : NormalizedAxisCrossing A P δ hyp s),
      P.positive ∈ N.middle.idealSide m s ∧
        Disjoint A.trace N.squareTrace ∧ Disjoint A.trace N.previousTrace := by
  classical
  let α := boundaryAction m δ hyp
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  have normalize {k : G} (B : LocallyShortestAxis v (MulAut.conj k a))
      (trace : B.trace = v.mapTotalSheet (translateIdentity k⁻¹) ⁻¹' A.trace)
      (sides : ∀ i, α k '' A.idealSide m i = B.idealSide m i)
      (separate : Disjoint P.points (P.translatedBy δ hyp k).points) (meet : (A.trace ∩ B.trace).Nonempty)
      (s : Bool) (forward : (P.translatedBy δ hyp k).positive ∈ A.idealSide m s)
      (back : P.positive ∈ B.idealSide m s) :
      ∃ (s : Bool) (N : NormalizedAxisCrossing A P δ hyp s),
        P.positive ∈ N.middle.idealSide m s ∧
          Disjoint A.trace N.squareTrace ∧ Disjoint A.trace N.previousTrace := by
    obtain ⟨N, sameSides, _, _⟩ := exists_normalized_axis_crossing A B P
      ambient oneEnd dim δ hyp positions trace sides separate meet s forward
    have reverse : P.positive ∈ N.middle.idealSide m s := (sameSides s).symm ▸ back
    exact ⟨s, N, reverse, normalized_reversing_square_disjoint N tf one base loops noThree dim reverse,
      normalized_crossing_previous_disjoint tf one base loops noThree dim δ hyp positions N⟩
  obtain ⟨B, trace, sides⟩ := A.exists_deck_translate δ hyp dim h
  let Q := P.translatedBy δ hyp h
  have apartB : Disjoint P.points Q.points := (P.translatedBy_points δ hyp h).symm ▸ apart
  have meet : (A.trace ∩ B.trace).Nonempty := trace.symm ▸ first
  obtain ⟨s, positive, negative⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp
    (Q.trivial_common_period_of_disjoint P δ hyp apartB.symm) (inter_comm A.trace B.trace ▸ meet)
  by_cases back : P.positive ∈ B.idealSide m s
  · exact normalize B trace sides apartB meet s positive back
  · let k := h * g
    let R := P.translatedBy δ hyp k
    obtain ⟨C, traceC, sidesC⟩ := A.exists_deck_translate δ hyp dim k
    have sameAction (x : X) (hx : x ∈ P.points) : α k x = α h x := by
      change α (h * g) x = _
      rw [map_mul, Homeomorph.mul_apply, fixes x hx]
    have samePoles : R.points = Q.points :=
      (P.translatedBy_points δ hyp k).trans
        ((Set.image_congr sameAction).trans (P.translatedBy_points δ hyp h).symm)
    have apartC : Disjoint P.points R.points := samePoles.symm ▸ apartB
    have positiveC : R.positive ∈ A.idealSide m s := by
      change α k P.positive ∈ A.idealSide m s
      rw [sameAction P.positive (mem_insert _ _)]
      exact positive
    have negativeC : R.negative ∈ A.idealSide m (!s) := by
      change α k P.negative ∈ A.idealSide m (!s)
      rw [sameAction P.negative (mem_insert_of_mem _ (mem_singleton _))]
      exact negative
    have meetC := A.traces_meet_of_poles_on_opposite_idealSides C P R ambient dim δ hyp
      (P.trivial_common_period_of_disjoint R δ hyp apartC) s positiveC negativeC
    have sameSide : C.idealSide m s = B.idealSide m (!s) := by
      calc
        _ = α k '' A.idealSide m s := (sidesC s).symm
        _ = α h '' (α g '' A.idealSide m s) := by
          rw [show k = h * g from rfl, map_mul, Set.image_image]
          rfl
        _ = _ := by rw [swaps, sides]
    have cover : P.positive ∈ B.idealSide m s ∪ B.idealSide m (!s) :=
      (B.idealSide_properties Q ambient dim δ hyp s).2.1.symm ▸ mem_univ _
    exact normalize C traceC sidesC apartC meetC s positiveC (sameSide.symm ▸ cover.resolve_left back)

/-- The least one-sided pattern excludes every intersecting independent
translate of its shortest square axis. -/
theorem disjoint_independent_translate_of_shortest_square_axis
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} (P : AxisPoles m (M.period ^ 2))
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2))
    {h : G} (apart : Disjoint P.points (boundaryAction m δ hyp h '' P.points)) :
    Disjoint A.trace (v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace) := by
  by_contra notDisjoint
  obtain ⟨H⟩ := AxisPoles.nonempty_of_injective_zpow δ hyp M.live
  have fixes (x : X) (hx : x ∈ P.points) : boundaryAction m δ hyp M.period x = x := by
    have agrees := congrFun (metricGroup_npowers M.period) 2
    have fixSquare := (congrArg (fun p => boundaryAction m δ hyp p x = x) agrees).mpr
      (P.period_fixes δ hyp hx)
    have inH : x ∈ H.points := CyclicWallTree.fixed_power_poles m δ hyp
      (metricGroup_injective_zpowers H.live) H.along_metric H.against_metric 2 (by decide) x fixSquare
    exact H.period_fixes δ hyp inH
  have swaps := idealSides_swap_of_minimal_oneSidedPattern M base loops dim δ hyp noThree A P
  obtain ⟨s, N, reverse, square, previous⟩ :=
    exists_good_reversing_crossing_of_swapped_sides tf one base loops noThree dim δ hyp
      A P positions fixes swaps apart (Set.not_disjoint_iff.mp notDisjoint)
  exact not_good_reversing_of_shortest_square
    M tf base loops (identityCover_subsingleton_end v m one base loops) dim δ hyp noThree
    c positions N square previous reverse

set_option linter.unusedVariables false in
/-- The least one-sided pattern excludes every intersecting independent
translate of its shortest square axis when the cut coordinates are distinct. -/
theorem disjoint_independent_translate_of_shortest_square
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} (P : AxisPoles m (M.period ^ 2))
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2))
    (distinct : Function.Injective (fun e => cutCoordinate v (M.period ^ 2) e (c.positions e)))
    {h : G} (apart : Disjoint P.points (boundaryAction m δ hyp h '' P.points)) :
    Disjoint A.trace (v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace) :=
  disjoint_independent_translate_of_shortest_square_axis M tf one base loops dim δ hyp noThree
    P c positions apart

/-- The square axis of the global one-sided minimum yields a cyclic splitting. -/
theorem cyclicSplitting_of_shortest_square
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} (P : AxisPoles m (M.period ^ 2))
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2)) :
    CyclicSplitting G := by
  apply cyclicSplitting_of_shortestCut_and_noncommensurable_translates v m dim one base loops noThree
    P.live tf c A.connected ((regularMidpointGraph v (M.period ^ 2) A.shore).connectedComponentMk A.edge)
  intro h independent
  have trivial : ∀ i j : ℤ, (M.period ^ 2) ^ i = (MulAut.conj h⁻¹ (M.period ^ 2)) ^ j →
      (M.period ^ 2) ^ i = 1 := by
    intro i j same
    apply independent i j
    have conjugate : MulAut.conj h (MulAut.conj h⁻¹ (M.period ^ 2)) = M.period ^ 2 := by
      simp only [MulAut.conj_apply, inv_inv]
      group
    calc
      MulAut.conj h ((M.period ^ 2) ^ i) = MulAut.conj h ((MulAut.conj h⁻¹ (M.period ^ 2)) ^ j) :=
        congrArg (MulAut.conj h : G → G) same
      _ = (M.period ^ 2) ^ j := by rw [map_zpow, conjugate]
  have apart := P.disjoint_of_trivial_common_period (P.translatedBy δ hyp h⁻¹) δ hyp trivial
  rw [P.translatedBy_points] at apart
  have disjoint := disjoint_independent_translate_of_shortest_square_axis
    M tf one base loops dim δ hyp noThree P c positions apart
  rw [inv_inv] at disjoint
  exact Or.inl (by simpa only [LocallyShortestAxis.trace, positions] using disjoint)

set_option linter.unusedVariables false in
/-- The one-sided minimum yields a cyclic splitting whenever the shortest
square axis has pairwise distinct cut coordinates. -/
theorem cyclicSplitting_of_shortest_square_with_distinct_cutCoordinates
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} (P : AxisPoles m (M.period ^ 2))
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2))
    (distinct : Function.Injective (fun e => cutCoordinate v (M.period ^ 2) e (c.positions e))) :
    CyclicSplitting G :=
  cyclicSplitting_of_shortest_square M tf one base loops dim δ hyp noThree P c positions

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSides_swap_of_exchanged_square_cut
#print axioms WellNestedWordProblem.Classification.idealSides_swap_of_minimal_oneSidedPattern
#print axioms WellNestedWordProblem.Classification.exists_good_reversing_crossing_of_swapped_sides
#print axioms WellNestedWordProblem.Classification.cyclicSplitting_of_shortest_square_with_distinct_cutCoordinates
#print axioms WellNestedWordProblem.Classification.cyclicSplitting_of_shortest_square
