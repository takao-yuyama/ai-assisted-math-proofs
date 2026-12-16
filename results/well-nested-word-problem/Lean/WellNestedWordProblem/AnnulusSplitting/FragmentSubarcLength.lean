import WellNestedWordProblem.AnnulusSplitting.ProjectedFragmentLength

/-! Compute the length of the pieces in a face cut out by crossing
tracks, allowing adjacent pieces to share an endpoint. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set MeasureTheory WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped UpperHalfPlane ENNReal

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentSubarcLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S U : Set (V × Geometry.Schreier.Vertex a)}

local notation "P(" p ")" => (fun e => cutCoordinate v a e (p e))

omit [Fintype V] in
/-- A cut arc in the normalized hyperbolic chart of its triangular face. -/
def cutGermIdealArc (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (t : unitInterval) : ℍ :=
  let s := cutNormalType v a S
  chordPoint (idealPoint_inTriangle P(p) (s := s) g)
    (idealPoint_inTriangle P(p) (s := s) (s.other g)) t

omit [Fintype V] in
/-- A closed interval of one arc has the length of its endpoint chord. -/
theorem cutGermLengthMeasure_Icc (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    {s t : unitInterval} (ordered : s ≤ t) :
    cutGermLengthMeasure p g (Icc s t) =
      ENNReal.ofReal (dist (cutGermIdealArc p g s) (cutGermIdealArc p g t)) := by
  unfold cutGermLengthMeasure cutGermIdealArc
  dsimp
  split_ifs with coincide
  · let N := cutNormalType v a S
    let x := idealPoint N P(p) g
    let hx := idealPoint_inTriangle P(p) (s := N) g
    let hy := idealPoint_inTriangle P(p) (s := N) (N.other g)
    have same : idealPoint N P(p) (N.other g) = x := coincide.symm
    have atEndpoint (u : unitInterval) : chordPoint hx hy u = x := by
      have pos := coordinates_chordPoint hx hy u
      have atBlend := pos.trans (congrArg (fun y : ℍ => blend (u : ℝ) (coordinates x) (coordinates y)) same)
      have add := dist_eq_add_dist_of_blend x (chordPoint hx hy u) x u.property atBlend
      rw [dist_self, dist_comm x (chordPoint hx hy u)] at add
      exact dist_eq_zero.mp (by linarith)
    change (0 : Measure unitInterval) _ = ENNReal.ofReal (dist (chordPoint hx hy s) (chordPoint hx hy t))
    rw [atEndpoint s, atEndpoint t, dist_self]
    simp
  · exact chordLengthMeasure_Icc _ _ coincide ordered

omit [Fintype V] in
private theorem cutGermLengthMeasure_biUnion_Icc_of_null_overlaps
    (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    {I : Type*} (pieces : Finset I) (lo hi : I → unitInterval) (ordered : ∀ i ∈ pieces, lo i ≤ hi i)
    (meet : (pieces : Set I).Pairwise (fun i j =>
      cutGermLengthMeasure p g (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)) = 0)) :
    cutGermLengthMeasure p g (⋃ i ∈ pieces, Icc (lo i) (hi i)) =
      ∑ i ∈ pieces, ENNReal.ofReal (dist (cutGermIdealArc p g (lo i)) (cutGermIdealArc p g (hi i))) := by
  rw [measure_biUnion_finset₀ (fun i hiMem j hjMem ne => meet hiMem hjMem ne)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet)]
  exact Finset.sum_congr rfl fun i hiMem => cutGermLengthMeasure_Icc p g (ordered i hiMem)

omit [Fintype V] in
/-- A finite set of pieces of an arc has the sum of their lengths when
distinct pieces overlap in at most one point. -/
theorem cutGermLengthMeasure_biUnion_Icc (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    {I : Type*} (pieces : Finset I) (lo hi : I → unitInterval) (ordered : ∀ i ∈ pieces, lo i ≤ hi i)
    (meet : (pieces : Set I).Pairwise (fun i j => (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Subsingleton)) :
    cutGermLengthMeasure p g (⋃ i ∈ pieces, Icc (lo i) (hi i)) =
      ∑ i ∈ pieces, ENNReal.ofReal (dist (cutGermIdealArc p g (lo i)) (cutGermIdealArc p g (hi i))) := by
  apply cutGermLengthMeasure_biUnion_Icc_of_null_overlaps p g pieces lo hi ordered
  intro i hiMem j hjMem ne
  by_cases existsPoint : (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Nonempty
  · obtain ⟨t, ht⟩ := existsPoint
    apply measure_mono_null _ (cutGermLengthMeasure_singleton p g t)
    intro u hu
    exact mem_singleton_iff.mpr (meet hiMem hjMem ne hu ht)
  · rw [not_nonempty_iff_eq_empty.mp existsPoint, measure_empty]

/-- A finite family of subarcs of a projected set fits within its
oriented length budget if overlaps on every germ have zero length. -/
theorem sum_length_le_two_mul_projectedCutLength
    (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition)
    (W : Set (CosetCover v (1 : G))) {J : Type*} [Fintype J]
    (germ : J → CutGerm v a S) (lo hi : J → unitInterval) (length : J → ℝ)
    (nonneg : ∀ j, 0 ≤ length j) (ordered : ∀ j, lo j ≤ hi j)
    (exactLength : ∀ j, cutGermLengthMeasure p (germ j) (Icc (lo j) (hi j)) = ENNReal.ofReal (length j))
    (inside : ∀ j, Icc (lo j) (hi j) ⊆
      cutGermArc p (germ j) ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' W))
    (meet : ∀ ⦃j k⦄, j ≠ k → germ j = germ k →
      cutGermLengthMeasure p (germ j) (Icc (lo j) (hi j) ∩ Icc (lo k) (hi k)) = 0) :
    ∑ j, length j ≤ 2 * projectedCutLength cut p W := by
  classical
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let _ : Finite (CutGerm v a S) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs (cutNormalType v a S)
  let _ : Fintype (CutGerm v a S) := Fintype.ofFinite _
  let index (h : CutGerm v a S) := Finset.univ.filter (fun j => germ j = h)
  let portion (h : CutGerm v a S) := cutGermArc p h ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' W)
  have perArc (h : CutGerm v a S) :
      ∑ j ∈ index h, length j ≤ (cutGermLengthMeasure p h (portion h)).toReal := by
    have whereGerm {j : J} (mem : j ∈ index h) : germ j = h := (Finset.mem_filter.mp mem).2
    have fit : (⋃ j ∈ index h, Icc (lo j) (hi j)) ⊆ portion h := by
      intro t ht
      simp only [mem_iUnion] at ht
      obtain ⟨j, hj, ht⟩ := ht
      have contained := inside j
      rw [whereGerm hj] at contained
      exact contained ht
    have sum := cutGermLengthMeasure_biUnion_Icc_of_null_overlaps p h (index h) lo hi
      (fun j _ => ordered j) (by
        intro j hj k hk ne
        rw [← whereGerm hj]
        exact meet ne ((whereGerm hj).trans (whereGerm hk).symm))
    have measured (j : J) (hj : j ∈ index h) :
        ENNReal.ofReal (dist (cutGermIdealArc p h (lo j)) (cutGermIdealArc p h (hi j))) =
          ENNReal.ofReal (length j) := by
      rw [← cutGermLengthMeasure_Icc p h (ordered j), ← whereGerm hj]
      exact exactLength j
    rw [Finset.sum_congr rfl measured, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => nonneg j)] at sum
    have finite : cutGermLengthMeasure p h (portion h) ≠ ⊤ := by
      refine ne_of_lt ((measure_mono (subset_univ _)).trans_lt ?_)
      rw [cutGermLengthMeasure_univ]
      exact ENNReal.ofReal_lt_top
    exact (ENNReal.ofReal_le_iff_le_toReal finite).mp (sum.symm.trans_le (measure_mono fit))
  calc
    _ = ∑ h, ∑ j ∈ index h, length j :=
      (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (germ j)) length).symm
    _ ≤ ∑ h, (cutGermLengthMeasure p h (portion h)).toReal := Finset.sum_le_sum fun h _ => perArc h
    _ = 2 * projectedCutLength cut p W := by
      unfold projectedCutLength
      change (∑ h, (cutGermLengthMeasure p h (portion h)).toReal) =
        2 * ((∑ h, (cutGermLengthMeasure p h (portion h)).toReal) / 2)
      ring

omit [Fintype V] in
/-- For two pieces meeting at a noncollinear corner, the chord between
their free endpoints is strictly shorter than the measured pieces. -/
theorem dist_lt_cutGermLengthMeasure_add_of_corner
    (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (q : CutEdge v a U → EdgePosition) (h : CutGerm v a U)
    {s t u w : unitInterval} (orderedLeft : s ≤ t) (orderedRight : u ≤ w)
    (join : cutGermIdealArc p g t = cutGermIdealArc q h u)
    (corner : NoncollinearAt (cutGermIdealArc p g s) (cutGermIdealArc p g t) (cutGermIdealArc q h w)) :
    dist (cutGermIdealArc p g s) (cutGermIdealArc q h w) <
      (cutGermLengthMeasure p g (Icc s t)).toReal + (cutGermLengthMeasure q h (Icc u w)).toReal := by
  rw [cutGermLengthMeasure_Icc p g orderedLeft, cutGermLengthMeasure_Icc q h orderedRight,
    ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg, ← join]
  exact dist_lt_dist_add_of_noncollinear _ _ _ corner

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
