import WellNestedWordProblem.AnnulusSplitting.AdjacentFragment
import WellNestedWordProblem.AnnulusSplitting.ReversingClippedTrack
import WellNestedWordProblem.AnnulusSplitting.TranslateNormalization

/-! A reversing triple gives a one-sided pattern on exactly the
band of its middle trace delimited by the two adjacent axes. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation WellNestedWordProblem.Classification WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingAdjacentTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

theorem preimage_inverse_deck_mul (g h : G) (F : Set Cover) :
    v.mapTotalSheet (translateIdentity (g * h)⁻¹) ⁻¹' F =
      v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹'
        (v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' F) := by
  rw [mul_inv_rev, mapTotalSheet_deck_mul]
  rfl

/-- The cut edges of an axis whose actual cut points lie in a fragment. -/
def LocallyShortestAxis.fragmentCutEdges {a : G} (B : LocallyShortestAxis v a) (F : Set Cover) :
    Set (RegularCutEdge v a B.shore) := {e | cutEdgePoint B.positions e ∈ F}

theorem LocallyShortestAxis.fragmentCutEdges_inter_trace {a : G} (B : LocallyShortestAxis v a)
    (F : Set Cover) : B.fragmentCutEdges (B.trace ∩ F) = B.fragmentCutEdges F := by
  ext e
  exact ⟨fun h => h.2, fun h => ⟨cutEdgePoint_mem_trace B.positions e, h⟩⟩

/-- A connected, embedded one-sided normal type supported on a given
fragment, with cut points above all its markers. -/
structure OneSidedPatternOnFragment {a : G} (B : LocallyShortestAxis v a) (g : G) (F : Set Cover) where
  weight : ℕ
  pattern : NormalType (LiftIncidence v (Geometry.Schreier.Vertex g)) (Fin weight)
  noncoorientable : pattern.Noncoorientable
  injective_edge : Function.Injective pattern.edge
  connected : pattern.arcGraph.Preconnected
  compact : IsCompact F
  weight_le : weight ≤ (B.fragmentCutEdges F).ncard
  markers : range pattern.edge ⊆
    (fun e : RegularCutEdge v a B.shore =>
      (cutEdgeCell v 1 (regularCutSide v a B.shore) e).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g)) '' B.fragmentCutEdges F

/-- The alternating orbit and its cyclic direction for a fragment of
the middle axis of a reversing triple. -/
structure ReversingFragmentOrbit {b : G} (B : LocallyShortestAxis v b) (Q : AxisPoles m b)
    (g : G) (F : Set (CosetCover v (1 : G))) where
  sign : Bool
  fragment : clippedShoreBoundary (B.geometricSideOrbit g sign) 0 = F
  poles : AxisPoles m g
  apart : Disjoint Q.points poles.points
  outside : ∀ k : ℤ, b ^ k ≠ g
  square : Disjoint B.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' B.trace)
  meetsFirst : (B.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' B.trace).Nonempty
  nested : ∀ n, closure (B.geometricSideOrbit g sign (n + 2)) ⊆ B.geometricSideOrbit g sign n
  thresholds : ∀ x : CosetCover v (1 : G), ∃ e o : ℤ,
    (∀ n, x ∈ B.geometricSideOrbit g sign (2 * n) ↔ n ≤ e) ∧
    (∀ n, x ∈ B.geometricSideOrbit g sign (2 * n + 1) ↔ n ≤ o)

set_option maxHeartbeats 1800000 in
/-- Apply the reversing construction with the middle axis as origin
and identify the component between its predecessor and successor. -/
theorem exists_oneSidedPatternOnFragment_and_orbit_of_reversing_adjacent_triple
    [SimplyConnectedSpace (RegularCover v)]
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {a b c g : G} (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (C : LocallyShortestAxis v c) (P : AxisPoles m a) (Q : AxisPoles m b) (H : AxisPoles m g)
    (middle : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)
    (next : C.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' B.trace)
    (sides : ∀ t, boundaryAction m δ hyp g '' A.idealSide m t = B.idealSide m t)
    (movePoles : boundaryAction m δ hyp g '' P.points = Q.points)
    (movePos : boundaryAction m δ hyp g P.positive = Q.positive)
    (apart : Disjoint P.points Q.points) (hit : (A.trace ∩ B.trace).Nonempty)
    (disjoint : Disjoint A.trace C.trace) (s j k : Bool)
    (forward : Q.positive ∈ A.idealSide m s) (backward : P.positive ∈ B.idealSide m s)
    (nested : closure (C.side k) ⊆ A.side j) :
    Nonempty (OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side j) \ C.side k)) ×
      ReversingFragmentOrbit B Q g (B.trace ∩ (closure (A.side j) \ C.side k))) := by
  let α := boundaryAction m δ hyp
  let f := regularDeckHomeomorph v g
  have ambient := liftedGraph_preconnected v 1 m base loops
  have middleSquare : Disjoint B.trace
      (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' B.trace) := by
    rw [show g ^ (2 : ℤ) = g * g from (zpow_natCast g 2).trans (pow_two g),
      preimage_inverse_deck_mul, ← next, middle]
    exact Set.disjoint_left.mpr fun _ first second => Set.disjoint_left.mp disjoint first second
  have middleHit : (B.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' B.trace).Nonempty := by
    obtain ⟨x, first, second⟩ := hit
    refine ⟨f x, ?_, ?_⟩
    · rw [middle]
      change f.symm (f x) ∈ A.trace
      simpa only [f.symm_apply_apply] using first
    · change f.symm (f x) ∈ B.trace
      simpa only [f.symm_apply_apply] using second
  have middleApart := disjoint_image_of_injective (α g).injective apart
  rw [movePoles] at middleApart
  have middleForward : α g Q.positive ∈ B.idealSide m s :=
    sides s ▸ mem_image_of_mem (α g) forward
  have middleBackward : α g⁻¹ Q.positive ∈ B.idealSide m s := by
    rw [← movePos, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact backward
  have prev : A.trace = v.mapTotalSheet (translateIdentity (g ^ (-1 : ℤ))⁻¹) ⁻¹' B.trace := by
    rw [zpow_neg_one, inv_inv, middle]
    ext z
    change z ∈ A.trace ↔ f.symm (f z) ∈ A.trace
    rw [f.symm_apply_apply]
  obtain ⟨t, _, n, q, last, compact, _, orientation, injective, connected, weight, markers, _⟩ :=
    exists_noncoorientable_pattern_with_markers_in_reversing_fragment
      base loops oneEnd dim δ hyp noThree B Q H middleApart middleHit middleSquare s middleForward middleBackward
  have fragment := B.clippedShoreBoundary_eq_between_adjacent_axes A C ambient dim t j k prev
    (by simpa only [zpow_one] using next) middleSquare last nested
  rw [fragment] at compact weight markers
  have outside (r : ℤ) (eq : b ^ r = g) : False := by
    have onQ : Q.positive ∈ Q.points := mem_insert _ _
    have fixed := Q.period_zpow_fixes δ hyp r onQ
    rw [eq] at fixed
    exact Set.disjoint_left.mp middleApart onQ ⟨Q.positive, onQ, fixed⟩
  exact ⟨⟨⟨n, q, orientation, injective, connected, compact, weight, markers⟩,
    ⟨t, fragment, H, Q.disjoint_of_disjoint_translate H δ hyp middleApart, outside, middleSquare, middleHit,
      B.closure_geometricSideOrbit_nested_of_disjoint_square t dim middleSquare last, last⟩⟩⟩

/-- A reversing adjacent triple supplies a one-sided pattern on its
middle fragment. -/
theorem exists_oneSidedPatternOnFragment_of_reversing_adjacent_triple
    [SimplyConnectedSpace (RegularCover v)]
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (noThree : ∀ h : G, Function.Injective (fun n : ℤ => h ^ n) → ¬ ThreeRelativeEnds m h)
    {a b c g : G} (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (C : LocallyShortestAxis v c) (P : AxisPoles m a) (Q : AxisPoles m b) (H : AxisPoles m g)
    (middle : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)
    (next : C.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' B.trace)
    (sides : ∀ t, boundaryAction m δ hyp g '' A.idealSide m t = B.idealSide m t)
    (movePoles : boundaryAction m δ hyp g '' P.points = Q.points)
    (movePos : boundaryAction m δ hyp g P.positive = Q.positive)
    (apart : Disjoint P.points Q.points) (hit : (A.trace ∩ B.trace).Nonempty)
    (disjoint : Disjoint A.trace C.trace) (s j k : Bool)
    (forward : Q.positive ∈ A.idealSide m s) (backward : P.positive ∈ B.idealSide m s)
    (nested : closure (C.side k) ⊆ A.side j) :
    Nonempty (OneSidedPatternOnFragment B g (B.trace ∩ (closure (A.side j) \ C.side k))) := by
  obtain ⟨pattern, _⟩ := exists_oneSidedPatternOnFragment_and_orbit_of_reversing_adjacent_triple
    base loops oneEnd dim δ hyp noThree A B C P Q H middle next sides movePoles movePos apart hit
    disjoint s j k forward backward nested
  exact ⟨pattern⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_oneSidedPatternOnFragment_of_reversing_adjacent_triple
