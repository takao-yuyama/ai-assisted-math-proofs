import WellNestedWordProblem.AnnulusSplitting.ProjectedFragmentLength
import WellNestedWordProblem.AnnulusSplitting.GeometricStripWeight
import WellNestedWordProblem.AnnulusSplitting.ComplementContact

/-! If the common points avoid the marked edges, closing the two
fragments does not change their lengths. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set MeasureTheory WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators ENNReal

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusClosedFragmentLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)

/-- An arc chart sees zero arclength on a second cut if no marked
point of the regular lift lies on that cut. -/
theorem cutGermLengthMeasure_preimage_other_cut_of_avoid_marks
    (p : CutEdge v a S → EdgePosition) {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (r : CutEdge v 1 U → EdgePosition)
    (miss : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 r)
    (g : CutGerm v a S) :
    cutGermLengthMeasure p g
      (cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' cutGeodesicTrace v 1 r)) = 0 := by
  let q := p ∘ projectRegularCutEdge v a
  let W := cutGeodesicTrace v 1 r
  let Z := cutGeodesicTrace v 1 q
  let π := v.mapTotalSheet (identityCosetToCoset a)
  have small (f : CoverCell v 1 3) :
      ((Z ∩ W) ∩ range (f.realization (by decide))).Subsingleton := by
    rcases cutGeodesicTrace_inter_face_subsingleton_or_arc v 1 q r f with one | ⟨h, all⟩
    · exact one
    have initial : cutGermArc q h.val 0 = cutEdgePoint q h.val.vertex :=
      (Path.source _).trans (geodesicVertex_eq_liftedEdgePoint v q h.val.vertex)
    have mark : cutGermArc q h.val 0 ∈ (Z ∩ W) ∩ range (f.realization (by decide)) :=
      all.symm ▸ mem_range_self (0 : unitInterval)
    exact (miss h.val.vertex (initial ▸ mark.1.2)).elim
  obtain ⟨h, preimage⟩ := exists_lift_cutGerm_preimage_eq_iUnion p g W
  rw [preimage]
  apply measure_iUnion_null
  intro k
  let σ := identityDeckSheet (a ^ k)
  let action := identityDeckSheet_action (a ^ k)
  let D := regularDeckHomeomorph v (a ^ k)
  let f := h.face.mapSheet σ action
  let arc := cutGermArc q h
  let Q := (fun t => D (arc t)) ⁻¹' W
  have inZ (t : unitInterval) : D (arc t) ∈ Z := by
    have old : arc t ∈ Z := cutGermArc_mem_cutGeodesicTrace q h t
    have eq := (mapTotalSheet_identityCosetToCoset_equal_iff a (arc t) (D (arc t))).mpr ⟨k, rfl⟩
    change _ ∈ cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) at old ⊢
    rw [← cutGeodesicTrace_preimage_identity] at old ⊢
    change π (D (arc t)) ∈ cutGeodesicTrace v a p
    change π (arc t) = π (D (arc t)) at eq
    rw [← eq]
    exact old
  have onFace (t : unitInterval) : D (arc t) ∈ range (f.realization (by decide)) := by
    obtain ⟨x, eq⟩ := (cutNormalType v 1 (regularCutSide v a S)).realizeArc_mem_realization
      (projectivePositions (fun e => cutCoordinate v 1 e (q e))) h rfl t
    refine ⟨x, ?_⟩
    rw [← v.mapTotalSheet_realization σ action h.face (by decide) x]
    exact congrArg (v.mapTotalSheet σ) eq
  have tiny : Q.Subsingleton := by
    intro s hs t ht
    apply (cutNormalType v 1 (regularCutSide v a S)).realizeArc_injective
      (projectivePositions (fun e => cutCoordinate v 1 e (q e))) h
    exact D.injective ((small f) ⟨⟨inZ s, hs⟩, onFace s⟩ ⟨⟨inZ t, ht⟩, onFace t⟩)
  change cutGermLengthMeasure p g Q = 0
  rcases Set.eq_empty_or_nonempty Q with empty | ⟨t, ht⟩
  · rw [empty, measure_empty]
  · have sub : Q ⊆ {t} := fun s hs => Set.mem_singleton_iff.mpr (tiny hs ht)
    exact le_antisymm ((measure_mono sub).trans_eq (cutGermLengthMeasure_singleton p g t)) bot_le

private theorem projectedCutLength_union_null (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (E : Set Cover) {W : Set Cover}
    (null : ∀ g : CutGerm v a S, cutGermLengthMeasure p g
      (cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' W)) = 0) :
    projectedCutLength cut p (E ∪ W) = projectedCutLength cut p E := by
  unfold projectedCutLength
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [image_union, preimage_union]
  apply congrArg ENNReal.toReal
  exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [null g, add_zero]))
    (measure_mono subset_union_left)

/-- Restricting a fragment to the full lift of the cut trace preserves
all parts seen by its downstairs arc charts. -/
theorem projectedCutLength_inter_lifted_trace (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (W : Set Cover) :
    projectedCutLength cut p (cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) ∩ W) =
      projectedCutLength cut p W := by
  let π := v.mapTotalSheet (identityCosetToCoset a)
  unfold projectedCutLength
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have preimages :
      cutGermArc p g ⁻¹' (π '' (cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) ∩ W)) =
        cutGermArc p g ⁻¹' (π '' W) := by
    refine Subset.antisymm (preimage_mono (image_mono inter_subset_right)) ?_
    rintro t ⟨x, hx, projects⟩
    refine ⟨x, ⟨?_, hx⟩, projects⟩
    rw [← cutGeodesicTrace_preimage_identity]
    change π x ∈ cutGeodesicTrace v a p
    rw [projects]
    exact cutGermArc_mem_cutGeodesicTrace p g t
  rw [preimages]

set_option maxHeartbeats 1100000 in
/-- In the absence of marked contacts with the initial and intermediate
boundaries, the two closed fragments of the trace account for exactly
the total length of one period. -/
theorem projectedCutLength_add_closed_geometricDeckOrbit_fragments
    (O₀ : Set Cover) (openO : IsOpen O₀) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (M : Set Cover) (openM : IsOpen M)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit a O₀ n ↔ n ≤ last)
    (inside : geometricDeckOrbit a O₀ 1 ⊆ M) (outside : M ⊆ geometricDeckOrbit a O₀ 0)
    {U W : Set (V × Geometry.Schreier.Vertex (1 : G))} (r : CutEdge v 1 U → EdgePosition)
    (q : CutEdge v 1 W → EdgePosition)
    (initial : closure (geometricDeckOrbit a O₀ 0) \ geometricDeckOrbit a O₀ 0 = cutGeodesicTrace v 1 r)
    (middle : closure M \ M = cutGeodesicTrace v 1 q)
    (missInitial : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 r)
    (missMiddle : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 q) :
    let Z := cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a)
    projectedCutLength cut p (Z ∩ (closure (geometricDeckOrbit a O₀ 0) \ M)) +
      projectedCutLength cut p (Z ∩ (closure M \ geometricDeckOrbit a O₀ 1)) = cutTotalLength v a cut p := by
  let O := geometricDeckOrbit a O₀ 0
  let I := geometricDeckOrbit a O₀ 1
  have enlarge {L R : Set Cover} (included : R ⊆ L) :
      closure L \ R = (L \ R) ∪ (closure L \ L) := by
    ext x
    constructor
    · intro hx
      by_cases belongs : x ∈ L
      · exact Or.inl ⟨belongs, hx.2⟩
      · exact Or.inr ⟨hx.1, belongs⟩
    · rintro (hx | hx)
      · exact ⟨subset_closure hx.1, hx.2⟩
      · exact ⟨hx.1, fun h => hx.2 (included h)⟩
  have fromStart : closure O \ M = (O \ M) ∪ cutGeodesicTrace v 1 r := by
    rw [enlarge outside, initial]
  have fromMiddle : closure M \ I = (M \ I) ∪ cutGeodesicTrace v 1 q := by
    rw [enlarge inside, middle]
  dsimp only
  rw [projectedCutLength_inter_lifted_trace, projectedCutLength_inter_lifted_trace, fromStart, fromMiddle,
    projectedCutLength_union_null cut p (O \ M)
      (cutGermLengthMeasure_preimage_other_cut_of_avoid_marks p r missInitial),
    projectedCutLength_union_null cut p (M \ I)
      (cutGermLengthMeasure_preimage_other_cut_of_avoid_marks p q missMiddle)]
  exact projectedCutLength_add_geometricDeckOrbit_strip O₀ openO cut p M openM threshold inside outside

/-- The two closed fragments of a positioned axis split the period length. -/
theorem LocallyShortestAxis.projectedCutLength_add_closed_fragments {d : G}
    (A : LocallyShortestAxis v d) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (i : Bool) (M : Set Cover) (openM : IsOpen M)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit a i n ↔ n ≤ last)
    (inside : A.geometricSideOrbit a i 1 ⊆ M) (outside : M ⊆ A.geometricSideOrbit a i 0)
    {U W : Set (V × Geometry.Schreier.Vertex (1 : G))} (r : CutEdge v 1 U → EdgePosition)
    (q : CutEdge v 1 W → EdgePosition)
    (initial : closure (A.geometricSideOrbit a i 0) \ A.geometricSideOrbit a i 0 = cutGeodesicTrace v 1 r)
    (middle : closure M \ M = cutGeodesicTrace v 1 q)
    (missInitial : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 r)
    (missMiddle : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 q) :
    let Z := cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a)
    projectedCutLength cut p (Z ∩ (closure (A.geometricSideOrbit a i 0) \ M)) +
      projectedCutLength cut p (Z ∩ (closure M \ A.geometricSideOrbit a i 1)) = cutTotalLength v a cut p :=
  projectedCutLength_add_closed_geometricDeckOrbit_fragments (A.side i)
    (isOpen_cutGeodesicSide v 1 A.positions dim i) cut p M openM threshold inside outside
      r q initial middle missInitial missMiddle

/-- Both closed fragments lie in the same half-open fundamental strip
after the initial boundary is removed. That boundary has zero length
in all of the transverse cyclic arc charts. -/
theorem project_geometricDeckOrbit_fragments_injOn_off_initial_boundary
    (O₀ : Set Cover) (p : CutEdge v a S → EdgePosition) (M : Set Cover)
    (threshold : ∀ z : CosetCover v (1 : G), ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit a O₀ n ↔ n ≤ last)
    (inside : geometricDeckOrbit a O₀ 1 ⊆ M) (outside : M ⊆ geometricDeckOrbit a O₀ 0)
    {U : Set (V × Geometry.Schreier.Vertex (1 : G))} (r : CutEdge v 1 U → EdgePosition)
    (initial : closure (geometricDeckOrbit a O₀ 0) \ geometricDeckOrbit a O₀ 0 = cutGeodesicTrace v 1 r)
    (missInitial : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 r) :
    let π := v.mapTotalSheet (identityCosetToCoset a)
    let O := geometricDeckOrbit a O₀ 0
    let I := geometricDeckOrbit a O₀ 1
    let E := closure O \ O
    Set.InjOn π ((closure O \ M) \ E) ∧ Set.InjOn π ((closure M \ I) \ E) ∧
      ∀ h : CutGerm v a S, cutGermLengthMeasure p h (cutGermArc p h ⁻¹' (π '' E)) = 0 := by
  let O := geometricDeckOrbit a O₀ 0
  let I := geometricDeckOrbit a O₀ 1
  let E := closure O \ O
  have strip : Set.InjOn (v.mapTotalSheet (identityCosetToCoset a)) (O \ I) := by
    intro x hx y hy equal
    let x₀ : {x : Cover | x ∈ O \ I} := ⟨x, hx⟩
    let y₀ : {x : Cover | x ∈ O \ I} := ⟨y, hy⟩
    exact congrArg Subtype.val ((project_geometricDeckOrbit_strip_bijective a O₀ threshold).injective
      (show v.mapTotalSheet (identityCosetToCoset a) x₀.val =
        v.mapTotalSheet (identityCosetToCoset a) y₀.val from equal))
  have inO {x : Cover} (closed : x ∈ closure O) (off : x ∉ E) : x ∈ O := by
    by_contra excluded
    exact off ⟨closed, excluded⟩
  have lower : ((closure O \ M) \ E) ⊆ O \ I := by
    intro x hx
    exact ⟨inO hx.1.1 hx.2, fun h => hx.1.2 (inside h)⟩
  have upper : ((closure M \ I) \ E) ⊆ O \ I := by
    intro x hx
    exact ⟨inO (closure_mono outside hx.1.1) hx.2, hx.1.2⟩
  refine ⟨strip.mono lower, strip.mono upper, ?_⟩
  intro h
  change cutGermLengthMeasure p h (cutGermArc p h ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' E)) = 0
  rw [show E = cutGeodesicTrace v 1 r from initial]
  exact cutGermLengthMeasure_preimage_other_cut_of_avoid_marks p r missInitial h

/-- The projection of the two positioned fragments is injective off the initial boundary. -/
theorem LocallyShortestAxis.project_geometric_period_fragments_injOn_off_initial_boundary {d : G}
    (A : LocallyShortestAxis v d) (p : CutEdge v a S → EdgePosition) (i : Bool) (M : Set Cover)
    (threshold : ∀ z : CosetCover v (1 : G), ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit a i n ↔ n ≤ last)
    (inside : A.geometricSideOrbit a i 1 ⊆ M) (outside : M ⊆ A.geometricSideOrbit a i 0)
    {U : Set (V × Geometry.Schreier.Vertex (1 : G))} (r : CutEdge v 1 U → EdgePosition)
    (initial : closure (A.geometricSideOrbit a i 0) \ A.geometricSideOrbit a i 0 = cutGeodesicTrace v 1 r)
    (missInitial : ∀ e : RegularCutEdge v a S,
      cutEdgePoint (p ∘ projectRegularCutEdge v a) e ∉ cutGeodesicTrace v 1 r) :
    let π := v.mapTotalSheet (identityCosetToCoset a)
    let O := A.geometricSideOrbit a i 0
    let I := A.geometricSideOrbit a i 1
    let E := closure O \ O
    Set.InjOn π ((closure O \ M) \ E) ∧ Set.InjOn π ((closure M \ I) \ E) ∧
      ∀ h : CutGerm v a S, cutGermLengthMeasure p h (cutGermArc p h ⁻¹' (π '' E)) = 0 :=
  project_geometricDeckOrbit_fragments_injOn_off_initial_boundary (A.side i) p M threshold inside outside
    r initial missInitial

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
