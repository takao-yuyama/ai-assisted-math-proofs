import WellNestedWordProblem.AnnulusSplitting.TransverseClippedSaving
import WellNestedWordProblem.AnnulusSplitting.NormalizedPerturbedPatterns
import WellNestedWordProblem.AnnulusSplitting.ShortestSquareCrossing

/-! A clipped corner saving above the period length increase contradicts
the global one-sided minimum in either reversing intersection case. -/

namespace WellNestedWordProblem.Classification

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedContactMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

set_option maxHeartbeats 5800000 in
/-- A saving above the increase in period length lets the two
replacement patterns beat the doubled one-sided minimum. -/
private theorem not_good_reversing_of_saving_above_period_growth
    [SimplyConnectedSpace (RegularCover v)] (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    (c : ShortestCut v a A.shore) (positions : A.positions = c.positions ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (weight : (crossingEdges (liftedGraph v a) A.shore).ncard ≤ 2 * M.weight)
    (length : (crossingEdges (liftedGraph v a) A.shore).ncard = 2 * M.weight →
      cutTotalLength v a c.cut c.positions ≤ 2 * M.hyperbolicLength)
    (localSaving :
      (∀ n : ℤ, closure (periodicCutSide c.positions (N.deck ^ (n + 2))⁻¹ s) ⊆
        periodicCutSide c.positions (N.deck ^ n)⁻¹ s) →
      ∃ (velocity : CutEdge v a A.shore → ℝ) (face : CoverCell v 1 3), Function.Injective velocity ∧
        ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
          let q := affineCutPositions c.positions velocity t
          let B : PositionedRegularCut v a := ⟨A.shore, c.cut, q ∘ projectRegularCutEdge v a⟩
          ∃ z : CosetCover v 1,
            cutFaceChordsCross v 1 (B.orbitCutPositions N.deck 0) (B.orbitCutPositions N.deck (-1)) face ∧
            z ∈ clippedShoreBoundary (B.geometricSideOrbit N.deck s) 0 ∧
            z ∈ clippedShoreBoundary (B.geometricSideOrbit N.deck s) (-1) ∧
            z ∈ range (face.realization (by decide)) ∧
            PreviousClippedSaving B N.deck s face z
              (cutTotalLength v a c.cut q - cutTotalLength v a c.cut c.positions)) :
    P.positive ∉ N.middle.idealSide m s := by
  intro reversing
  let g := N.deck
  let h := a⁻¹ * g
  let ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨nested, _, _, _, ⟨upperPole⟩⟩ :=
    normalized_reversing_periodicCutSide_data tf ambient oneEnd dim δ hyp positions N
      reversing squareDisjoint previousDisjoint
  obtain ⟨_, _, _, _, ⟨lowerPole⟩, _⟩ :=
    normalized_reversing_lower_periodicCutSide_data tf ambient oneEnd dim δ hyp positions N
      reversing squareDisjoint previousDisjoint
  obtain ⟨velocity, face, injective, saved⟩ := localSaving nested
  have patterns := eventually_affineCutPositions_normalized_reversing_length_with_corner_saving
    tf base loops oneEnd dim δ hyp noThree positions N reversing squareDisjoint previousDisjoint velocity injective
  obtain ⟨t, corners, comparison⟩ := (saved.and patterns).exists
  obtain ⟨z, cross, clipZero, clipPrevious, inFace, saving⟩ := corners
  obtain ⟨lower, upper, counts, compareWeight⟩ := comparison face
  have lowMin := M.least_weight h lower.weight lower.pattern lowerPole.live
    lower.noncoorientable lower.injective_edge
  have highMin := M.least_weight g upper.weight upper.pattern upperPole.live
    upper.noncoorientable upper.injective_edge
  let n := (crossingEdges (liftedGraph v a) A.shore).ncard
  have counts' : lower.weight + upper.weight ≤ n := counts
  have lowerWeight : M.weight = lower.weight := by omega
  have upperWeight : M.weight = upper.weight := by omega
  have periodWeight : n = 2 * M.weight := by omega
  obtain ⟨pLower, pUpper, _, compareCorners⟩ := compareWeight (by omega)
  have indices : (0 : ℤ) ≠ -1 := by decide
  obtain ⟨left, right, l, r, leftEnd, rightEnd, _, total⟩ :=
    compareCorners 0 (-1) z indices cross clipZero clipPrevious inFace
  have savedAtJoint := saving left right l r leftEnd rightEnd
  let q := affineCutPositions c.positions velocity t
  change cutTotalLength v a c.cut q - cutTotalLength v a c.cut c.positions <
    left.cornerSaving right l r at savedAtJoint
  change lower.hyperbolicLength pLower + upper.hyperbolicLength pUpper + left.cornerSaving right l r ≤
    cutTotalLength v a c.cut q at total
  have less : lower.hyperbolicLength pLower + upper.hyperbolicLength pUpper <
      cutTotalLength v a c.cut c.positions := by
    linarith only [savedAtJoint, total]
  let _ := lower.finite_germs
  let _ := upper.finite_germs
  have projLower : lower.hyperbolicLength pLower =
      NormalPattern.hyperbolicLength K lower.weight ((LiftedCell.incidenceCover v (Schreier.Vertex h)).project
        lower.pattern) pLower :=
    ((LiftedCell.incidenceCover v (Schreier.Vertex h)).project_totalLength lower.pattern
      (hyperbolicCost K) pLower).symm
  have projUpper : upper.hyperbolicLength pUpper =
      NormalPattern.hyperbolicLength K upper.weight ((LiftedCell.incidenceCover v (Schreier.Vertex g)).project
        upper.pattern) pUpper :=
    ((LiftedCell.incidenceCover v (Schreier.Vertex g)).project_totalLength upper.pattern
      (hyperbolicCost K) pUpper).symm
  have lowLength := M.length_le_of_weight_eq lower.pattern pLower lowerWeight lowerPole.live
    lower.noncoorientable lower.injective_edge
  have highLength := M.length_le_of_weight_eq upper.pattern pUpper upperWeight upperPole.live
    upper.noncoorientable upper.injective_edge
  rw [← projLower] at lowLength
  rw [← projUpper] at highLength
  have lengthBound := length periodWeight
  linarith only [lowLength, highLength, less, lengthBound]

set_option maxHeartbeats 5800000 in
/-- The comparison with twice the least one-sided complexity excludes
a good reversing crossing whose chord meetings are all nontransverse. -/
theorem not_good_reversing_contact_of_doubled_minimum_bound
    [SimplyConnectedSpace (RegularCover v)] (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    (c : ShortestCut v a A.shore) (positions : A.positions = c.positions ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (noTransverse :
      let U := regularCutSide v a A.shore
      let E : CutEdge v 1 (translateVertex N.deck ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
        sheetCutEdgeEquiv v 1 (identityDeckSheet N.deck) (identityDeckSheet_action N.deck)
      ∀ f : CoverCell v 1 3, ¬ cutFaceChordsCross v 1 A.positions (A.positions ∘ E) f)
    (weight : (crossingEdges (liftedGraph v a) A.shore).ncard ≤ 2 * M.weight)
    (length : (crossingEdges (liftedGraph v a) A.shore).ncard = 2 * M.weight →
      cutTotalLength v a c.cut c.positions ≤ 2 * M.hyperbolicLength) :
    P.positive ∉ N.middle.idealSide m s := by
  apply not_good_reversing_of_saving_above_period_growth M tf base loops oneEnd dim δ hyp noThree
    c positions N squareDisjoint previousDisjoint weight length
  intro nested
  let g := N.deck
  let ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨_, _, outside, _, _, _⟩ :=
    exists_pulledBack_period_strip_of_normalized_crossing tf ambient oneEnd dim δ hyp positions N
      squareDisjoint previousDisjoint
  obtain ⟨first, second, sameFace, sharedEdge, meet, depart⟩ :=
    exists_departing_contact_of_normalized_crossing dim N noTransverse
  rw [positions] at meet depart
  obtain ⟨velocity, σ, injective, σPos, saved⟩ :=
    c.exists_affine_previous_clipped_saving g outside dim s nested first second sameFace sharedEdge meet depart
  refine ⟨velocity, first.face, injective, ?_⟩
  filter_upwards [saved, (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, t ∈ Ioi (0 : ℝ))]
    with t data positiveTime
  obtain ⟨z, cross, zero, previous, inFace, saving⟩ := data
  exact ⟨z, cross, zero, previous, inFace, fun left right l r leftEnd rightEnd =>
    (le_add_of_nonneg_right (mul_nonneg σPos.le positiveTime.le)).trans_lt
      (saving left right l r leftEnd rightEnd)⟩

set_option maxHeartbeats 5800000 in
/-- The fixed saving at a transverse face also contradicts the
doubled one-sided minimum when marks elsewhere can coincide. -/
theorem not_good_reversing_transverse_of_doubled_minimum_bound
    [SimplyConnectedSpace (RegularCover v)] (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    (c : ShortestCut v a A.shore) (positions : A.positions = c.positions ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (transverse :
      let U := regularCutSide v a A.shore
      let E : CutEdge v 1 (translateVertex N.deck ⁻¹' U) ≃ RegularCutEdge v a A.shore :=
        sheetCutEdgeEquiv v 1 (identityDeckSheet N.deck) (identityDeckSheet_action N.deck)
      ∃ f : CoverCell v 1 3, cutFaceChordsCross v 1 A.positions (A.positions ∘ E) f)
    (weight : (crossingEdges (liftedGraph v a) A.shore).ncard ≤ 2 * M.weight)
    (length : (crossingEdges (liftedGraph v a) A.shore).ncard = 2 * M.weight →
      cutTotalLength v a c.cut c.positions ≤ 2 * M.hyperbolicLength) :
    P.positive ∉ N.middle.idealSide m s := by
  apply not_good_reversing_of_saving_above_period_growth M tf base loops oneEnd dim δ hyp noThree
    c positions N squareDisjoint previousDisjoint weight length
  intro nested
  obtain ⟨f, first, second, hf, jf, cross⟩ := transverse
  rw [positions] at cross
  classical
  let I := CutEdge v a A.shore
  let _ : Finite I := c.cut.finite_crossingEdges.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let velocity (e : I) : ℝ := ((Fintype.equivFin I e).val : ℝ)
  have injective : Function.Injective velocity := by
    intro e e' eq
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    change ((Fintype.equivFin I e).val : ℝ) = ((Fintype.equivFin I e').val : ℝ) at eq
    exact_mod_cast eq
  obtain ⟨margin, pos, saved⟩ := c.eventually_affine_previous_clipped_saving_of_transverse
    N.deck dim s nested velocity injective first second (hf.trans jf.symm) cross
  refine ⟨velocity, first.face, injective, saved.mono ?_⟩
  intro t data
  obtain ⟨z, faceCross, zero, previous, inFace, saving⟩ := data
  exact ⟨z, faceCross, zero, previous, inFace, fun left right l r leftEnd rightEnd =>
    (le_add_of_nonneg_right pos.le).trans_lt (saving left right l r leftEnd rightEnd)⟩

/-- The least one-sided pattern supplies the doubled bound for the
square cover even when no original face intersection is transverse. -/
theorem not_good_reversing_contact_of_shortest_square
    [SimplyConnectedSpace (RegularCover v)] (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} {P : AxisPoles m (M.period ^ 2)}
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (noTransverse :
      let U := regularCutSide v (M.period ^ 2) A.shore
      let E : CutEdge v 1 (translateVertex N.deck ⁻¹' U) ≃ RegularCutEdge v (M.period ^ 2) A.shore :=
        sheetCutEdgeEquiv v 1 (identityDeckSheet N.deck) (identityDeckSheet_action N.deck)
      ∀ f : CoverCell v 1 3, ¬ cutFaceChordsCross v 1 A.positions (A.positions ∘ E) f) :
    P.positive ∉ N.middle.idealSide m s := by
  let _ := identityCover_simplyConnected v
  let _ : Infinite A.shore := c.cut.leftInfinite.to_subtype
  let _ : Infinite (V × Schreier.Vertex (M.period ^ 2)) :=
    Infinite.of_injective (fun x : A.shore => x.val) Subtype.val_injective
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨weight, length⟩ := M.shortestCut_bound ambient (u, Schreier.vertex 1 1) c
  exact not_good_reversing_contact_of_doubled_minimum_bound M tf base loops oneEnd dim δ hyp noThree
    c positions N squareDisjoint previousDisjoint noTransverse weight length

/-- A shortest axis in the square cover of the globally least one-sided
pattern has no good reversing crossing. -/
theorem not_good_reversing_of_shortest_square
    [SimplyConnectedSpace (RegularCover v)] (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v (M.period ^ 2)} {P : AxisPoles m (M.period ^ 2)}
    (c : ShortestCut v (M.period ^ 2) A.shore)
    (positions : A.positions = c.positions ∘ projectRegularCutEdge v (M.period ^ 2))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    P.positive ∉ N.middle.idealSide m s := by
  let _ := identityCover_simplyConnected v
  let _ : Infinite A.shore := c.cut.leftInfinite.to_subtype
  let _ : Infinite (V × Schreier.Vertex (M.period ^ 2)) :=
    Infinite.of_injective (fun x : A.shore => x.val) Subtype.val_injective
  have ambient := liftedGraph_preconnected v 1 m base loops
  obtain ⟨weight, length⟩ := M.shortestCut_bound ambient (u, Schreier.vertex 1 1) c
  let E : CutEdge v 1 (translateVertex N.deck ⁻¹' regularCutSide v (M.period ^ 2) A.shore) ≃
      RegularCutEdge v (M.period ^ 2) A.shore :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet N.deck) (identityDeckSheet_action N.deck)
  by_cases transverse : ∃ f : CoverCell v 1 3, cutFaceChordsCross v 1 A.positions (A.positions ∘ E) f
  · exact not_good_reversing_transverse_of_doubled_minimum_bound M tf base loops oneEnd dim δ hyp noThree
      c positions N squareDisjoint previousDisjoint transverse weight length
  · exact not_good_reversing_contact_of_doubled_minimum_bound M tf base loops oneEnd dim δ hyp noThree
      c positions N squareDisjoint previousDisjoint (fun f cross => transverse ⟨f, cross⟩) weight length

end

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.not_good_reversing_contact_of_doubled_minimum_bound
#print axioms WellNestedWordProblem.Classification.not_good_reversing_contact_of_shortest_square

#print axioms WellNestedWordProblem.Classification.not_good_reversing_of_shortest_square
