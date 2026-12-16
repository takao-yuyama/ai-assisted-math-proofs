import WellNestedWordProblem.AnnulusSplitting.PowerOrbitMinimum
import WellNestedWordProblem.AnnulusSplitting.SheetCutTransport

/-! A deck-invariant shortest cut exists upstairs: intersect a finite
orbit of shortest cuts oriented towards the same end. Its descent
compares all minima downstairs with a minimum upstairs. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPowerMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (n : ℕ)

private theorem powerDeck_pow_rightTranslate (k : ℕ) (h : G) (x : Geometry.Schreier.Vertex (a^n)) :
    (Geometry.Schreier.powerDeck a (a^n) n rfl ^ k) (Geometry.Schreier.rightTranslate (a^n) h x) =
      Geometry.Schreier.rightTranslate (a^n) h ((Geometry.Schreier.powerDeck a (a^n) n rfl ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,
      Geometry.Schreier.powerDeck_rightTranslate (a := a) (n := n) rfl]

private theorem shortest_deckTranslate {U : Set (V × Geometry.Schreier.Vertex (a^n))}
    (up : ShortestCut v (a^n) U) (i : Fin n) :
    ∃ translated : ShortestCut v (a^n) (deckPowerShore a n i U),
      ∀ (e : CutEdge v (a^n) (deckPowerShore a n i U)) (d : CutEdge v (a^n) U),
        d.val = ((powerDeckVertex a n ^ i.val) e.val.1,(powerDeckVertex a n ^ i.val) e.val.2) →
          translated.positions e = up.positions d := by
  let σ := (Geometry.Schreier.powerDeck a (a^n) n rfl)^i.val
  have action := powerDeck_pow_rightTranslate a n i.val
  obtain ⟨m,positions⟩ := ShortestCut.exists_sheetPullback v (a^n) σ action up
  have eq : sheetVertexEquiv (V := V) (a^n) σ ⁻¹' U = deckPowerShore a n i U := by
    ext x
    change (x.1,σ x.2) ∈ U ↔ (powerDeckVertex a n ^ i.val) x ∈ U
    rw [powerDeckVertex_pow_apply]
  rw [← eq]
  refine ⟨m,fun e d hit => ?_⟩
  rw [positions]
  change up.positions (sheetCutEdgeEquiv v (a^n) σ action e) = up.positions d
  apply congrArg up.positions
  apply Subtype.ext
  change ((e.val.1.1,σ e.val.1.2),(e.val.2.1,σ e.val.2.2)) = d.val
  rw [hit,powerDeckVertex_pow_apply,powerDeckVertex_pow_apply]

private theorem position_invariance_transport {b : G} {U W : Set (V × Geometry.Schreier.Vertex b)}
    (equal : U = W) (m : ShortestCut v b U)
    (R : ((V × Geometry.Schreier.Vertex b) × (V × Geometry.Schreier.Vertex b)) →
      ((V × Geometry.Schreier.Vertex b) × (V × Geometry.Schreier.Vertex b)) → Prop)
    (fixed : ∀ e d : CutEdge v b U, R e.val d.val → m.positions d = m.positions e) :
    ∀ e d : CutEdge v b W, R e.val d.val → (equal ▸ m : ShortestCut v b W).positions d =
      (equal ▸ m : ShortestCut v b W).positions e := by
  subst W
  exact fixed

/-- A shortest cut in a two-ended cyclic cover lifts to a shortest cut
in a positive-power cover with at most two ends, once a shortest cut
in that cover exists. This is the positioned-cut form of Lemma 7.5. -/
theorem ShortestCut.powerLift {S : Set (V × Geometry.Schreier.Vertex a)} (down : ShortestCut v a S)
    {U : Set (V × Geometry.Schreier.Vertex (a^n))}
    (up : ShortestCut v (a^n) U) (positive : 0 < n)
    (infinite : Function.Injective (fun j : ℤ => a^j))
    (connected : (liftedGraph v (a^n)).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v (a^n)).end, Function.Injective f) :
    ∃ lift : ShortestCut v (a^n) (powerCutSide v a n S),
      lift.positions = powerCutPositions v a n down.positions := by
  have translations (i : Fin n) := shortest_deckTranslate v a n up i
  choose family positions using translations
  obtain ⟨W,minimum,shoreFixed,coordinatesFixed⟩ :=
    exists_deckInvariant_shortestCut_of_translates v a n up down.cut positive connected noThree family positions
  let B := powerGraphToCoset v a n '' W
  have shore : powerCutSide v a n B = W :=
    powerCutSide_image_of_invariant v a n positive W shoreFixed
  let invariant : ShortestCut v (a^n) (powerCutSide v a n B) := shore.symm ▸ minimum
  have fixed (e : CutEdge v (a^n) (powerCutSide v a n B)) :
      invariant.positions (powerDeckCutEdge v a n 1 e) = invariant.positions e := by
    let D := powerDeckVertex (V := V) a n
    let R (x y : (V × Geometry.Schreier.Vertex (a^n)) × (V × Geometry.Schreier.Vertex (a^n))) :=
      y = (D x.1,D x.2)
    apply position_invariance_transport v shore.symm minimum R coordinatesFixed
    change ((D^1) e.val.1,(D^1) e.val.2) = (D e.val.1,D e.val.2)
    rw [pow_one]
  exact ShortestCut.power_of_saturated_minimum v a n down invariant positive infinite
    (powerCutPositions_constant_of_deck v a n positive invariant.positions fixed)

/-- The upstairs minimum required for the comparison exists for a finite
presentation of a one-ended group with simply connected regular cover. -/
theorem ShortestCut.powerLift_of_oneEnded {T : Type} {ev : T → G}
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    {S : Set (V × Geometry.Schreier.Vertex a)} (down : ShortestCut v a S)
    (m : Marking ev) (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (positive : 0 < n) (infinite : Function.Injective (fun j : ℤ => a^j))
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v (a^n)).end, Function.Injective f) :
    ∃ lift : ShortestCut v (a^n) (powerCutSide v a n S),
      lift.positions = powerCutPositions v a n down.positions := by
  have finite := finiteCut_power v a n down.cut positive
  have joined := liftedGraph_preconnected v (a^n) m connected loops
  obtain ⟨_,_,p,essential,least,shortest⟩ :=
    exists_edgeEssential_hyperbolic_minimizer v (a^n) m one connected loops finite
  obtain ⟨_,up,_,_,_⟩ := exists_cut_of_shortest_edgeEssential_pattern v (a^n) p essential joined least shortest
  exact ShortestCut.powerLift v a n down up positive infinite joined noThree

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.powerLift
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.powerLift_of_oneEnded
