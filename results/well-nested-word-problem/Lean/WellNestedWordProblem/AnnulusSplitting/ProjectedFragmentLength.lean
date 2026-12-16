import WellNestedWordProblem.AnnulusSplitting.PeriodStripProjection
import WellNestedWordProblem.AnnulusSplitting.CutTraceProjection
import WNNormalPatternProjectiveArcLength
import WellNestedWordProblem.AnnulusSplitting.CutTotalLength

/-! Measure portions of a periodic track by their arcs in the cyclic
cover, and split one period at an intermediate open shore. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set MeasureTheory WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped BigOperators ENNReal

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusProjectedFragmentLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)

local instance instMeasurableSpaceCosetCoverOfNat_wNAnnulusProjectedFragmentLength : MeasurableSpace Cover := borel Cover
local instance instBorelSpaceCosetCoverOfNat_wNAnnulusProjectedFragmentLength : BorelSpace Cover := ⟨rfl⟩

local notation "P(" p ")" => (fun e => cutCoordinate v a e (p e))

/-- The projectively parametrized oriented arc of a cut. -/
abbrev cutGermArc (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (t : unitInterval) : CosetCover v a :=
  (cutNormalType v a S).realizeArc (projectivePositions P(p)) g t

theorem continuous_cutGermArc (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S) :
    Continuous (cutGermArc p g) :=
  ((cutNormalType v a S).realizeArc (projectivePositions P(p)) g).continuous

theorem cutGermArc_mem_cutGeodesicTrace (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (t : unitInterval) : cutGermArc p g t ∈ cutGeodesicTrace v a p := by
  rw [cutGeodesicTrace_eq_projective_trace]
  by_cases atStart : t = 0
  · subst t
    exact Or.inl ⟨g.vertex, (Path.source _).symm⟩
  by_cases atFinish : t = 1
  · subst t
    exact Or.inl ⟨((cutNormalType v a S).other g).vertex, (Path.target _).symm⟩
  have left : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.property.1 (fun h => atStart (Subtype.ext h.symm))
  have right : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.property.2 (fun h => atFinish (Subtype.ext h))
  exact Or.inr ⟨g, t, ⟨left, right⟩, rfl⟩

/-- Arclength on the parameter interval of a cut germ. -/
def cutGermLengthMeasure (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S) :
    Measure unitInterval := by
  classical
  let s := cutNormalType v a S
  have h₁ := idealPoint_inTriangle P(p) (s := s) g
  have h₂ := idealPoint_inTriangle P(p) (s := s) (s.other g)
  exact if different : idealPoint s P(p) g ≠ idealPoint s P(p) (s.other g)
    then chordLengthMeasure h₁ h₂ different else 0

omit [Fintype V] in
theorem cutGermLengthMeasure_univ (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S) :
    cutGermLengthMeasure p g univ =
      ENNReal.ofReal ((cutNormalType v a S).germLength (liftedHyperbolicCost v a) P(p) g) := by
  have length := germLength_eq_ideal_dist (cutNormalType v a S) P(p) g
  unfold cutGermLengthMeasure
  dsimp
  split_ifs with coincide
  · rw [length, coincide, dist_self]
    simp
  · rw [chordLengthMeasure_univ, length]

omit [Fintype V] in
theorem cutGermLengthMeasure_singleton (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) (t : unitInterval) : cutGermLengthMeasure p g {t} = 0 := by
  unfold cutGermLengthMeasure
  dsimp
  split_ifs
  · simp
  · rw [chordLengthMeasure_singleton]

omit [Fintype V] in
private theorem cutGermLengthMeasure_apply_ne_top (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) (T : Set unitInterval) : cutGermLengthMeasure p g T ≠ ⊤ := by
  apply ne_of_lt ((measure_mono (subset_univ T)).trans_lt ?_)
  rw [cutGermLengthMeasure_univ]
  exact ENNReal.ofReal_lt_top

/-- In a downstairs arc chart, take the preimage of a projected set by
using all cyclic translates of a single lifted arc. -/
theorem exists_lift_cutGerm_preimage_eq_iUnion (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) (W : Set Cover) :
    let q := p ∘ projectRegularCutEdge v a
    ∃ h : CutGerm v 1 (regularCutSide v a S),
      cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' W) =
        ⋃ k : ℤ, (fun t => regularDeckHomeomorph v (a ^ k) (cutGermArc q h t)) ⁻¹' W := by
  let π := v.mapTotalSheet (identityCosetToCoset a)
  let q := p ∘ projectRegularCutEdge v a
  obtain ⟨h, projects⟩ := exists_lift_cutGerm_realizeArc v (identityCosetToCoset a)
    (identityCosetToCoset_equivariant a) p (identityCosetToCoset_onto a) g
  let lifted := cutGermArc q h
  have moves (t : unitInterval) : π (lifted t) = cutGermArc p g t := projects t
  refine ⟨h, ?_⟩
  ext t
  constructor
  · rintro ⟨x, inside, eq⟩
    have equal : π (lifted t) = π x := (moves t).trans eq.symm
    obtain ⟨k, move⟩ := (mapTotalSheet_identityCosetToCoset_equal_iff a _ _).mp equal
    exact mem_iUnion.mpr ⟨k, show regularDeckHomeomorph v (a ^ k) (lifted t) ∈ W from move.symm ▸ inside⟩
  · intro present
    obtain ⟨k, inside⟩ := mem_iUnion.mp present
    let x := regularDeckHomeomorph v (a ^ k) (lifted t)
    have equal := (mapTotalSheet_identityCosetToCoset_equal_iff a (lifted t) x).mpr ⟨k, rfl⟩
    exact ⟨x, inside, equal.symm.trans (moves t)⟩

theorem measurableSet_cutGermArc_preimage_image (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) {W : Set Cover} (measurable : MeasurableSet W) :
    MeasurableSet (cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' W)) := by
  obtain ⟨h, preimage⟩ := exists_lift_cutGerm_preimage_eq_iUnion p g W
  rw [preimage]
  exact MeasurableSet.iUnion fun k => measurable.preimage
    ((regularDeckHomeomorph v (a ^ k)).continuous.comp (continuous_cutGermArc (p ∘ projectRegularCutEdge v a) h)).measurable

private theorem finiteCutGerms (cut : FiniteCut (liftedGraph v a) S) : Finite (CutGerm v a S) :=
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs (cutNormalType v a S)

/-- Length represented by a subset of the regular cover, measured in
the corresponding arcs of the cyclic cover. Both arc orientations
give the usual factor of one half. -/
def projectedCutLength (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition)
    (W : Set Cover) : ℝ := by
  let _ := finiteCutGerms cut
  let _ := Fintype.ofFinite (CutGerm v a S)
  exact (∑ g : CutGerm v a S,
    (cutGermLengthMeasure p g (cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' W))).toReal) / 2

theorem projectedCutLength_eq_cutTotalLength_of_image_univ (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) {W : Set Cover}
    (onto : v.mapTotalSheet (identityCosetToCoset a) '' W = univ) :
    projectedCutLength cut p W = cutTotalLength v a cut p := by
  unfold projectedCutLength cutTotalLength NormalType.totalLength
  simp only [onto, preimage_univ, cutGermLengthMeasure_univ]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact ENNReal.toReal_ofReal (hyperbolicCost_nonneg _ _ _ _)

theorem projectedCutLength_union (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition)
    {U W : Set Cover} (measurable : MeasurableSet W)
    (apart : Disjoint (v.mapTotalSheet (identityCosetToCoset a) '' U)
      (v.mapTotalSheet (identityCosetToCoset a) '' W)) :
    projectedCutLength cut p (U ∪ W) = projectedCutLength cut p U + projectedCutLength cut p W := by
  unfold projectedCutLength
  dsimp only
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [image_union, preimage_union,
    measure_union (apart.preimage _) (measurableSet_cutGermArc_preimage_image p g measurable),
    ENNReal.toReal_add (cutGermLengthMeasure_apply_ne_top p g _) (cutGermLengthMeasure_apply_ne_top p g _)]

set_option maxHeartbeats 950000 in
/-- Splitting the half-open fundamental strip at a nested intermediate
shore allocates exactly one period's total hyperbolic length. -/
theorem projectedCutLength_add_geometricDeckOrbit_strip
    (O : Set Cover) (openO : IsOpen O) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (M : Set Cover) (openM : IsOpen M)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit a O n ↔ n ≤ last)
    (inside : geometricDeckOrbit a O 1 ⊆ M) (outside : M ⊆ geometricDeckOrbit a O 0) :
    projectedCutLength cut p (geometricDeckOrbit a O 0 \ M) +
      projectedCutLength cut p (M \ geometricDeckOrbit a O 1) = cutTotalLength v a cut p := by
  let outer := geometricDeckOrbit a O 0
  let inner := geometricDeckOrbit a O 1
  let π := v.mapTotalSheet (identityCosetToCoset a)
  have bij := project_geometricDeckOrbit_strip_bijective a O threshold
  have apart : Disjoint (π '' (outer \ M)) (π '' (M \ inner)) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, projects⟩ ⟨y, hy, same⟩
    have xStrip : x ∈ outer \ inner := ⟨hx.1, fun h => hx.2 (inside h)⟩
    have yStrip : y ∈ outer \ inner := ⟨outside hy.1, hy.2⟩
    have preimages : (⟨x, xStrip⟩ : {z : Cover // z ∈ outer \ inner}) = ⟨y, yStrip⟩ :=
      bij.injective (projects.trans same.symm)
    have xy : x = y := congrArg Subtype.val preimages
    exact hx.2 (xy.symm ▸ hy.1)
  have union_eq : (outer \ M) ∪ (M \ inner) = outer \ inner := by
    ext z
    constructor
    · rintro (hx | hy)
      · exact ⟨hx.1, fun h => hx.2 (inside h)⟩
      · exact ⟨outside hy.1, hy.2⟩
    · intro hz
      by_cases hm : z ∈ M
      · exact Or.inr ⟨hm, hz.2⟩
      · exact Or.inl ⟨hz.1, hm⟩
  have onto : π '' (outer \ inner) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, eq⟩ := bij.surjective y
    exact ⟨x.val, x.property, eq⟩
  have innerOpen : IsOpen inner := openO.preimage (continuous_mapTotalSheet_deck _)
  have measured : MeasurableSet (M \ inner) := openM.measurableSet.diff innerOpen.measurableSet
  change projectedCutLength cut p (outer \ M) + projectedCutLength cut p (M \ inner) = _
  rw [← projectedCutLength_union cut p measured apart, union_eq]
  exact projectedCutLength_eq_cutTotalLength_of_image_univ cut p onto

/-- One period of length, split at an intermediate shore of a positioned axis. -/
theorem LocallyShortestAxis.projectedCutLength_add_geometric_period_strip {d : G}
    (A : LocallyShortestAxis v d) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (i : Bool) (M : Set Cover) (openM : IsOpen M)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit a i n ↔ n ≤ last)
    (inside : A.geometricSideOrbit a i 1 ⊆ M) (outside : M ⊆ A.geometricSideOrbit a i 0) :
    projectedCutLength cut p (A.geometricSideOrbit a i 0 \ M) +
      projectedCutLength cut p (M \ A.geometricSideOrbit a i 1) = cutTotalLength v a cut p :=
  projectedCutLength_add_geometricDeckOrbit_strip (A.side i)
    (isOpen_cutGeodesicSide v 1 A.positions dim i) cut p M openM threshold inside outside

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
