import WellNestedWordProblem.AnnulusSplitting.OneSidedMinimum
import WellNestedWordProblem.AnnulusSplitting.ReversingFragmentLength

/-! The two shorter replacements contradict a global one-sided minimum
when the middle period is bounded by the doubled minimum. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {b c : G}

def MinimalOneSidedNormalType.hyperbolicLength (M : MinimalOneSidedNormalType v) : ℝ :=
  Geometry.NormalPattern.hyperbolicLength K M.weight
    ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex M.period)).project M.pattern) M.positions

theorem OneSidedPatternOnFragment.hyperbolicLength_eq_projected {B : LocallyShortestAxis v b}
    {F : Set (CosetCover v (1 : G))} (Q : OneSidedPatternOnFragment B c F) (q : Positions Q.weight) :
    Q.hyperbolicLength q =
      Geometry.NormalPattern.hyperbolicLength K Q.weight
        ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c)).project Q.pattern) q := by
  let _ := Q.finite_germs
  exact ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c)).project_totalLength
    Q.pattern (hyperbolicCost K) q).symm

theorem MinimalOneSidedNormalType.length_le_of_weight_eq (M : MinimalOneSidedNormalType v)
    {c : G} {n : ℕ} (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin n)) (q : Positions n)
    (weight : M.weight = n) (live : Function.Injective (fun j : ℤ => c ^ j))
    (bad : r.Noncoorientable) (injective : Function.Injective r.edge) :
    M.hyperbolicLength ≤
      Geometry.NormalPattern.hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c)).project r) q := by
  subst n
  exact M.least_length c r q live bad injective

/-- Two actual one-sided replacements cannot fit within twice the minimum
weight and strictly beat twice the minimum length at equal weight. -/
theorem MinimalOneSidedNormalType.not_period_bound_of_shorter_pair
    (M : MinimalOneSidedNormalType v) {B : LocallyShortestAxis v b} {g k : G}
    {F C : Set (CosetCover v (1 : G))}
    (lower : OneSidedPatternOnFragment B k F) (upper : OneSidedPatternOnFragment B g C)
    (liveLower : Function.Injective (fun j : ℤ => k ^ j)) (liveUpper : Function.Injective (fun j : ℤ => g ^ j))
    {n : ℕ} {L : ℝ}
    (counts : lower.weight + upper.weight ≤ n)
    (shortens : lower.weight + upper.weight = n →
      ∃ (p : Positions lower.weight) (q : Positions upper.weight),
        lower.hyperbolicLength p + upper.hyperbolicLength q < L)
    (weight : n ≤ 2 * M.weight) (length : n = 2 * M.weight → L ≤ 2 * M.hyperbolicLength) :
    False := by
  have lowMin := M.least_weight k lower.weight lower.pattern liveLower lower.noncoorientable lower.injective_edge
  have upMin := M.least_weight g upper.weight upper.pattern liveUpper upper.noncoorientable upper.injective_edge
  have low : M.weight = lower.weight := by omega
  have up : M.weight = upper.weight := by omega
  obtain ⟨p, q, shorter⟩ := shortens (by omega)
  have lowLength := M.length_le_of_weight_eq lower.pattern p low liveLower lower.noncoorientable lower.injective_edge
  have upLength := M.length_le_of_weight_eq upper.pattern q up liveUpper upper.noncoorientable upper.injective_edge
  rw [← lower.hyperbolicLength_eq_projected p] at lowLength
  rw [← upper.hyperbolicLength_eq_projected q] at upLength
  have periodLength := length (by omega)
  linarith only [lowLength, upLength, shorter, periodLength]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

/-- At distinct cut coordinates, the only complexity input needed to
exclude a good reversing crossing is the doubled bound on its middle period. -/
theorem not_good_reversing_crossing_of_doubled_minimum_bound
    [SimplyConnectedSpace (RegularCover v)]
    (M : MinimalOneSidedNormalType v)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace)
    (weight :
      (crossingEdges (liftedGraph v (MulAut.conj N.deck a)) N.middle.shore).ncard ≤ 2 * M.weight)
    (length : ∀ pB : CutEdge v (MulAut.conj N.deck a) N.middle.shore → EdgePosition,
      N.middle.positions = pB ∘ projectRegularCutEdge v (MulAut.conj N.deck a) →
      (crossingEdges (liftedGraph v (MulAut.conj N.deck a)) N.middle.shore).ncard = 2 * M.weight →
      cutTotalLength v (MulAut.conj N.deck a) N.middle.finiteCut pB ≤ 2 * M.hyperbolicLength) :
    P.positive ∉ N.middle.idealSide m s := by
  intro reversing
  let g := N.deck
  let k := g * a⁻¹
  let act := boundaryAction m δ hyp
  obtain ⟨_, _, _, _, agrees⟩ := normalized_crossing_previous_transport dim δ hyp positions N
  have moveG : act g '' P.points = N.poles.points := (P.translatedBy_points δ hyp g).symm
  have moveK : act k '' P.points = N.poles.points := (Set.image_congr agrees).trans moveG
  obtain ⟨Gdir⟩ := P.nonempty_of_disjoint_translate δ hyp tf (moveG.symm ▸ N.apart)
  obtain ⟨Kdir⟩ := P.nonempty_of_disjoint_translate δ hyp tf (moveK.symm ▸ N.apart)
  obtain ⟨pB, _, _, _, lower, upper, positionsB, _, _, _, counts, _, shortens⟩ :=
    exists_oneSidedPatterns_with_period_length_comparison_in_good_reversing_crossing
      tf base loops oneEnd dim δ hyp noThree positions distinct N reversing squareDisjoint previousDisjoint
  exact M.not_period_bound_of_shorter_pair lower upper Kdir.live Gdir.live counts shortens weight
    (length pB positionsB)

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.MinimalOneSidedNormalType.not_period_bound_of_shorter_pair
#print axioms WellNestedWordProblem.Classification.not_good_reversing_crossing_of_doubled_minimum_bound
