import WellNestedWordProblem.AnnulusSplitting.PreservingTraceOrbit
import WellNestedWordProblem.AnnulusSplitting.GeometricAlternation
import WellNestedWordProblem.AnnulusSplitting.OppositeSquareTranslates

/-! In a good preserving triple the two fragment periods have large
sides with opposite signs. The closed small sides in each orbit are
disjoint at nonadjacent indices. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingClosedOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 3300000 in
/-- The positive pole of the square translate selects the side
containing both poles of the translating element. The opposite closed
geometric sides of nonadjacent iterates are disjoint. -/
theorem LocallyShortestAxis.preserving_closedSideOrbit
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s))
    (r : Bool) (positiveSquare : boundaryAction m δ hyp (g ^ 2) P.positive ∈ A.idealSide m r) :
    (H.positive ∈ A.idealSide m r ∧ H.negative ∈ A.idealSide m r) ∧
      ∀ i j : ℤ, i + 1 < j →
        Disjoint (closure (A.geometricSideOrbit g (!r) i)) (closure (A.geometricSideOrbit g (!r) j)) := by
  let α := boundaryAction m δ hyp
  have ambient := liftedGraph_preconnected v 1 m base loops
  have oneEnd := identityCover_subsingleton_end v m one base loops
  obtain ⟨t, positive, negative⟩ := poles_share_idealSide_of_preserving_crossing_disjoint_square
    ambient oneEnd dim δ hyp A P H apart meet square s forward backward
  have atSquare := A.disjoint_small_idealSides_of_disjoint_power_trace P H ambient oneEnd dim δ hyp apart
    t positive negative 2 (by decide) square
  have smallMember : α (g ^ 2) P.positive ∈ α (g ^ 2) '' A.idealSide m (!t) :=
    mem_image_of_mem _ (A.poles_subset_idealSide P ambient dim δ hyp (!t) (mem_insert _ _))
  have same : r = t := by
    by_contra diff
    exact Set.disjoint_left.mp atSquare (Bool.eq_not_of_ne diff ▸ positiveSquare) smallMember
  subst r
  refine ⟨⟨positive, negative⟩, ?_⟩
  have later := A.disjoint_later_translates_of_preserving_crossing one base loops dim δ hyp
    P H apart meet square s forward backward
  have natural (n : ℕ) (ln : 1 < n) :
      Disjoint (closure (A.geometricSideOrbit g (!t) 0)) (closure (A.geometricSideOrbit g (!t) (n : ℤ))) := by
    have awayTrace := later n ln
    obtain ⟨B, shore, trace, sides⟩ := A.exists_deck_translate_with_shore δ hyp dim (g ^ n)
    let Q := P.translatedBy δ hyp (g ^ n)
    have apartSide := A.disjoint_small_idealSides_of_disjoint_power_trace P H ambient oneEnd dim δ hyp
      apart t positive negative n (by omega) awayTrace
    have sideB : B.side (!t) = A.geometricSideOrbit g (!t) (n : ℤ) := by
      change B.side (!t) = v.mapTotalSheet (translateIdentity (g ^ (n : ℤ))⁻¹) ⁻¹' A.side (!t)
      rw [zpow_natCast]
      exact A.side_eq_deck_preimage B (g ^ n)⁻¹ ambient dim trace shore (!t)
    rw [A.geometricSideOrbit_zero, ← sideB]
    exact A.disjoint_closed_sides_of_disjoint_idealSides B P Q ambient dim δ hyp (trace.symm ▸ awayTrace)
      (!t) (!t) (sides (!t) ▸ apartSide)
  intro i j gap
  let n := (j - i).toNat
  have cast : (n : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  let f := regularDeckHomeomorph v (g ^ i)
  have moved (l : ℤ) : f '' closure (A.geometricSideOrbit g (!t) l) =
      closure (A.geometricSideOrbit g (!t) (l + i)) := by
    rw [f.image_closure, A.image_geometricSideOrbit_deck]
  have result := disjoint_image_of_injective f.injective (natural n (by omega))
  rwa [moved, moved, zero_add, cast, show j - i + i = j by omega] at result

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingClosedOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

set_option maxHeartbeats 2200000 in
/-- The second period of a normalized preserving crossing moves the
reference axis to the same middle axis and has the opposite square side. -/
theorem preserving_previous_crossing_data
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {δ : ℕ} {hyp : Rips.FourPoint (wordDistance m) δ}
    {a : G} {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s) (preserving : P.positive ∈ N.middle.idealSide m (!s))
    (previous : Disjoint A.trace N.previousTrace) :
    let α := boundaryAction m δ hyp
    let k := N.deck * a⁻¹
    Disjoint P.points (α k '' P.points) ∧
      (A.trace ∩ v.mapTotalSheet (translateIdentity k⁻¹) ⁻¹' A.trace).Nonempty ∧
      Disjoint A.trace (v.mapTotalSheet (translateIdentity (k ^ 2)⁻¹) ⁻¹' A.trace) ∧
      α k P.positive ∈ A.idealSide m s ∧ α k⁻¹ P.positive ∈ A.idealSide m (!s) ∧
      α (k ^ 2) P.positive ∈ A.idealSide m (!s) := by
  let α := boundaryAction m δ hyp
  let k := N.deck * a⁻¹
  have apart : Disjoint P.points (α N.deck '' P.points) := P.translatedBy_points δ hyp N.deck ▸ N.apart
  obtain ⟨product, squareTrace, kTrace, kSides, kOnPoles⟩ :=
    normalized_crossing_previous_transport dim δ hyp positions N
  have apartK : Disjoint P.points (α k '' P.points) := (Set.image_congr kOnPoles).symm ▸ apart
  have forwardK : α k P.positive ∈ A.idealSide m s := (kOnPoles _ (mem_insert _ _)).symm ▸ N.forward
  have backwardK : α k⁻¹ P.positive ∈ A.idealSide m (!s) := by
    obtain ⟨x, inside, moved⟩ := (kSides (!s)).symm ▸ preserving
    have movedK : α k x = P.positive := moved
    have equal : α k⁻¹ P.positive = x := by
      rw [← movedK, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    exact equal.symm ▸ inside
  have endK : α (k ^ 2) P.positive ∈ A.idealSide m (!s) := by
    rw [pow_two, map_mul, Homeomorph.mul_apply, kOnPoles _ (mem_insert _ _),
      ← Homeomorph.mul_apply, ← map_mul, product]
    exact N.previous_positive
  exact ⟨apartK, kTrace ▸ N.meets, squareTrace.symm ▸ previous, forwardK, backwardK, endK⟩

set_option maxHeartbeats 3200000 in
/-- The two periods in a normalized preserving crossing have fixed
poles on opposite sides of the reference trace. For each period,
closed copies of the other side are disjoint beyond their neighbors. -/
theorem normalized_preserving_closed_orbit_sides
    [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ b : G, IsOfFinOrder b → b = 1)
    (one : OneEnded ev) (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {a : G} {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s) (preserving : P.positive ∈ N.middle.idealSide m (!s))
    (square : Disjoint A.trace N.squareTrace) (previous : Disjoint A.trace N.previousTrace) :
    let k := N.deck * a⁻¹
    ∃ (H : AxisPoles m N.deck) (J : AxisPoles m k),
      (H.positive ∈ A.idealSide m s ∧ H.negative ∈ A.idealSide m s) ∧
      (J.positive ∈ A.idealSide m (!s) ∧ J.negative ∈ A.idealSide m (!s)) ∧
      (∀ i j : ℤ, i + 1 < j → Disjoint (closure (A.geometricSideOrbit N.deck (!s) i))
        (closure (A.geometricSideOrbit N.deck (!s) j))) ∧
      ∀ i j : ℤ, i + 1 < j → Disjoint (closure (A.geometricSideOrbit k s i))
        (closure (A.geometricSideOrbit k s j)) := by
  let α := boundaryAction m δ hyp
  let k := N.deck * a⁻¹
  have apart : Disjoint P.points (α N.deck '' P.points) := P.translatedBy_points δ hyp N.deck ▸ N.apart
  obtain ⟨H⟩ := P.nonempty_of_disjoint_translate δ hyp tf apart
  obtain ⟨polesH, orbitH⟩ := A.preserving_closedSideOrbit one base loops dim δ hyp P H apart
    (N.trace_eq ▸ N.meets) square s N.forward (N.backward_of_middle_side preserving) s N.square_positive
  obtain ⟨apartK, meetK, squareK, forwardK, backwardK, endK⟩ :=
    preserving_previous_crossing_data dim positions N preserving previous
  obtain ⟨J⟩ := P.nonempty_of_disjoint_translate δ hyp tf apartK
  obtain ⟨polesJ, orbitJ⟩ := A.preserving_closedSideOrbit one base loops dim δ hyp P J apartK
    meetK squareK s forwardK backwardK (!s) endK
  exact ⟨H, J, polesH, polesJ, orbitH, by simpa only [Bool.not_not] using orbitJ⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.preserving_closedSideOrbit
#print axioms WellNestedWordProblem.Classification.preserving_previous_crossing_data
#print axioms WellNestedWordProblem.Classification.normalized_preserving_closed_orbit_sides
