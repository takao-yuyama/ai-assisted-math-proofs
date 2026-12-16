import WellNestedWordProblem.AnnulusSplitting.CrossingStripGeometry
import WellNestedWordProblem.AnnulusSplitting.IntegerCoordinates
import WellNestedWordProblem.AnnulusSplitting.GeometricSideOrbit

/-! A strip between consecutive disjoint translates supplies a
fundamental set of regular cut edges for the middle cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingStripWeight {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

/-- Use the first endpoint of each oriented cut edge to choose
membership in the half-open strip. -/
def LocallyShortestAxis.regularCutEdgesInPeriodStrip {a b : G} (F : LocallyShortestAxis v a)
    (S : Set (V × Geometry.Schreier.Vertex b)) (i : Bool) : Set (RegularCutEdge v b S) :=
  {e | e.val.1 ∈ F.vertexSideOrbit b i 0 ∧ e.val.1 ∉ F.vertexSideOrbit b i 1}

set_option maxHeartbeats 900000 in
/-- Exactly one lift of each downstairs cut edge is represented in
the strip, when every vertex has a last containing shore. -/
theorem LocallyShortestAxis.project_regularCutEdgesInPeriodStrip_bijective {a b : G}
    (F : LocallyShortestAxis v a) (S : Set (V × Geometry.Schreier.Vertex b)) (i : Bool)
    (threshold : ∀ x : V × Geometry.Schreier.Vertex (1 : G), ∃ last : ℤ,
      ∀ n : ℤ, x ∈ F.vertexSideOrbit b i n ↔ n ≤ last) :
    Function.Bijective (fun e : F.regularCutEdgesInPeriodStrip S i => projectRegularCutEdge v b e.val) := by
  let U := F.regularCutEdgesInPeriodStrip S i
  have inside_iff {e : RegularCutEdge v b S} {last : ℤ}
      (ends : ∀ n : ℤ, e.val.1 ∈ F.vertexSideOrbit b i n ↔ n ≤ last) : e ∈ U ↔ last = 0 := by
    change (e.val.1 ∈ F.vertexSideOrbit b i 0 ∧ e.val.1 ∉ F.vertexSideOrbit b i 1) ↔ last = 0
    rw [ends 0, ends 1]
    omega
  have moved (e : RegularCutEdge v b S) (k last : ℤ)
      (ends : ∀ n : ℤ, e.val.1 ∈ F.vertexSideOrbit b i n ↔ n ≤ last) :
      ∀ n : ℤ, (translateRegularMidpointGraph v b S k e).val.1 ∈ F.vertexSideOrbit b i n ↔
        n ≤ last + k := by
    intro n
    change vertexDeckPower b k e.val.1 ∈ F.vertexSideOrbit b i n ↔ n ≤ last + k
    have shift := F.vertexSideOrbit_shift b i (n - k) k e.val.1
    rw [sub_add_cancel] at shift
    rw [shift, ends]
    omega
  constructor
  · intro e f equal
    obtain ⟨k, action⟩ := exists_translate_of_projectRegularCutEdge_eq v b equal
    obtain ⟨last, ends⟩ := threshold e.val.val.1
    have zero := (inside_iff ends).mp e.property
    have shifted : translateRegularMidpointGraph v b S k e.val ∈ U := action.symm ▸ f.property
    have sum := (inside_iff (moved e.val k last ends)).mp shifted
    have stepZero : k = 0 := by omega
    subst k
    have stay : translateRegularMidpointGraph v b S 0 e.val = e.val := by
      apply Subtype.ext
      change (translateVertex (b ^ (0 : ℤ)) e.val.val.1, translateVertex (b ^ (0 : ℤ)) e.val.val.2) = e.val.val
      rw [zpow_zero, translateVertex_one, translateVertex_one]
    exact Subtype.ext (stay.symm.trans action)
  · intro q
    obtain ⟨e, he⟩ := projectRegularCutEdge_surjective v b q
    obtain ⟨last, ends⟩ := threshold e.val.1
    let f := translateRegularMidpointGraph v b S (-last) e
    have hf : f ∈ U := (inside_iff (moved e (-last) last ends)).mpr (add_neg_cancel last)
    exact ⟨⟨f, hf⟩, (projectRegularCutEdge_translate v b e (-last)).trans he⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCrossingStripWeight {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a : G}

local notation "D" => liftedGraph v (1 : G)

set_option maxHeartbeats 2200000 in
/-- The predecessor and square bound a strip with nested geometric
sides. The strip represents one period both on vertices and on the cover itself. -/
theorem good_crossing_axes_of_period_strip [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let b := MulAut.conj N.deck a
    let h := N.deck * a⁻¹
    let d := MulAut.conj (h * N.deck) a
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      C.vertexSide i = F.vertexSideOrbit b i 1 ∧ closure (C.side i) ⊆ F.side i ∧
      (∀ x : V × Schreier.Vertex (1 : G), ∃ last : ℤ,
        ∀ n : ℤ, x ∈ F.vertexSideOrbit b i n ↔ n ≤ last) ∧
      (∀ z : CosetCover v (1 : G), ∃ last : ℤ,
        ∀ n : ℤ, z ∈ F.geometricSideOrbit b i n ↔ n ≤ last) ∧
      IsCompact (N.middle.trace ∩ F.trace) := by
  let α := boundaryAction m δ hyp
  let b := MulAut.conj N.deck a
  let h := N.deck * a⁻¹
  obtain ⟨product, _, _, _, hOnPoles⟩ := normalized_crossing_previous_transport dim δ hyp positions N
  obtain ⟨F, trace, _⟩ := A.exists_deck_translate δ hyp dim (h * N.deck)
  have previous : F.trace = N.previousTrace := by
    change F.trace = v.mapTotalSheet (translateIdentity (b⁻¹ * N.deck ^ 2)⁻¹) ⁻¹' A.trace
    rw [trace, product]
  have next : v.mapTotalSheet (translateIdentity b⁻¹) ⁻¹' F.trace = N.squareTrace := by
    change v.mapTotalSheet (translateIdentity b⁻¹) ⁻¹' F.trace =
      v.mapTotalSheet (translateIdentity (N.deck ^ 2)⁻¹) ⁻¹' A.trace
    rw [trace, product]
    have multiply : b * (b⁻¹ * N.deck ^ 2) = N.deck ^ 2 := by group
    calc
      _ = v.mapTotalSheet (translateIdentity (b * (b⁻¹ * N.deck ^ 2))⁻¹) ⁻¹' A.trace := by
        conv_rhs =>
          rw [mul_inv_rev b (b⁻¹ * N.deck ^ 2),
            mapTotalSheet_deck_mul v (b⁻¹ * N.deck ^ 2)⁻¹ b⁻¹]
        rfl
      _ = _ := by rw [multiply]
  have geometry := good_crossing_squares_in_opposite_geodesic_sides tf ambient dim δ hyp positions
    N squareDisjoint previousDisjoint
  have apartTrace : Disjoint F.trace (v.mapTotalSheet (translateIdentity b⁻¹) ⁻¹' F.trace) := by
    rw [next, previous]
    exact geometry.2.2.1.symm
  have meets : (N.middle.trace ∩ F.trace).Nonempty := previous.symm ▸ geometry.2.2.2.2
  let Q := P.translatedBy δ hyp (h * N.deck)
  have relative : α h '' P.points = N.poles.points :=
    (Set.image_congr hOnPoles).trans (P.translatedBy_points δ hyp N.deck).symm
  have moves : α h '' N.poles.points = Q.points := by
    rw [NormalizedAxisCrossing.poles, P.translatedBy_points, P.translatedBy_points, Set.image_image,
      map_mul α h N.deck]
    rfl
  have apart := disjoint_image_of_injective (α h).injective N.apart
  rw [relative, moves] at apart
  obtain ⟨i, positive, negative⟩ := N.middle.poles_on_opposite_idealSides N.poles F Q
    ambient oneEnd dim δ hyp (N.poles.trivial_common_period_of_disjoint Q δ hyp apart) meets
  have threshold := F.vertexSideOrbit_last_of_disjoint_translate Q N.poles ambient dim δ hyp
    apart.symm i positive negative apartTrace
  obtain ⟨C, traceC, shoreC, nested⟩ := F.exists_deck_translate_with_closure_side_subset Q N.poles
    ambient dim δ hyp apart.symm i positive negative apartTrace
  have geometric := F.geometricSideOrbit_last_of_disjoint_translate Q N.poles ambient dim δ hyp
    apart.symm i positive negative apartTrace
  have compact : IsCompact (N.middle.trace ∩ F.trace) :=
    isCompact_regularCutGeodesicTraces_inter v b _
      (N.poles.trivial_common_period_of_disjoint Q δ hyp apart)
      N.middle.finiteCut F.finiteCut N.middle.positions F.positions
  exact ⟨F, C, i, previous, traceC.trans next, shoreC, nested, threshold, geometric, compact⟩

/-- The predecessor and square bound a strip with nested geometric
sides. The half-open vertex strip has exactly one representative of
each middle cut edge in the cyclic cover. -/
theorem good_crossing_middle_cut_weight_in_period_strip [SimplyConnectedSpace (RegularCover v)]
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    {A : LocallyShortestAxis v a} {P : AxisPoles m a}
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    {s : Bool} (N : NormalizedAxisCrossing A P δ hyp s)
    (squareDisjoint : Disjoint A.trace N.squareTrace) (previousDisjoint : Disjoint A.trace N.previousTrace) :
    let b := MulAut.conj N.deck a
    let h := N.deck * a⁻¹
    let d := MulAut.conj (h * N.deck) a
    ∃ (F : LocallyShortestAxis v d) (C : LocallyShortestAxis v (MulAut.conj b d)) (i : Bool),
      F.trace = N.previousTrace ∧ C.trace = N.squareTrace ∧
      C.vertexSide i = F.vertexSideOrbit b i 1 ∧ closure (C.side i) ⊆ F.side i ∧
      Function.Bijective (fun e : F.regularCutEdgesInPeriodStrip N.middle.shore i =>
        projectRegularCutEdge v b e.val) ∧
      (F.regularCutEdgesInPeriodStrip N.middle.shore i).ncard =
        (crossingEdges (liftedGraph v b) N.middle.shore).ncard := by
  obtain ⟨F, C, i, previous, square, shore, nested, threshold, _, _⟩ :=
    good_crossing_axes_of_period_strip tf ambient oneEnd dim δ hyp positions N squareDisjoint previousDisjoint
  have bijective := F.project_regularCutEdgesInPeriodStrip_bijective N.middle.shore i threshold
  exact ⟨F, C, i, previous, square, shore, nested, bijective, Nat.card_congr (Equiv.ofBijective _ bijective)⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.project_regularCutEdgesInPeriodStrip_bijective
#print axioms WellNestedWordProblem.Classification.good_crossing_middle_cut_weight_in_period_strip

#print axioms WellNestedWordProblem.Classification.good_crossing_axes_of_period_strip
