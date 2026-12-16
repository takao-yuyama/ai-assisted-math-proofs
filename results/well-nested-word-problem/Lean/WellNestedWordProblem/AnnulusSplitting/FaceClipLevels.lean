import WellNestedWordProblem.AnnulusSplitting.FragmentArcIntervals

/-! The two clipping conditions on one face arc are weak affine
inequalities. Their zeros are exactly the possible interior joints. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

private abbrev segmentLevel (a b : ℝ) (t : unitInterval) : ℝ :=
  AffineMap.lineMap a b (t : ℝ)

private theorem segmentLevel_strictMono {a b : ℝ} (h : a < b) :
    StrictMono (segmentLevel a b) := by
  intro s t before
  have lt : (s : ℝ) < (t : ℝ) := before
  simp only [segmentLevel, AffineMap.lineMap_apply_ring']
  nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)]

private theorem segmentLevel_strictAnti {a b : ℝ} (h : b < a) :
    StrictAnti (segmentLevel a b) := by
  intro s t before
  have lt : (s : ℝ) < (t : ℝ) := before
  simp only [segmentLevel, AffineMap.lineMap_apply_ring']
  nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)]

private theorem segmentLevel_endpoints_ne_of_zero {a b : ℝ} (nonzero : a ≠ 0)
    {t : unitInterval} (zero : segmentLevel a b t = 0) : a ≠ b := by
  intro same
  subst b
  apply nonzero
  simpa [segmentLevel, AffineMap.lineMap_apply_ring'] using zero

private theorem segmentLevel_zero_subsingleton {a b : ℝ} (nonzero : a ≠ 0) :
    {t : unitInterval | segmentLevel a b t = 0}.Subsingleton := by
  intro s hs t ht
  have different := segmentLevel_endpoints_ne_of_zero nonzero hs
  rcases lt_or_gt_of_ne different with up | down
  · exact (segmentLevel_strictMono up).injective (hs.trans ht.symm)
  · exact (segmentLevel_strictAnti down).injective (hs.trans ht.symm)

private theorem isOpen_strict_segmentLevel (a b : ℝ) :
    IsOpen {t : unitInterval | 0 < segmentLevel a b t} := by
  have form : segmentLevel a b = fun t : unitInterval => (t : ℝ) * (b - a) + a :=
    funext fun t => AffineMap.lineMap_apply_ring' a b (t : ℝ)
  have cont : Continuous (segmentLevel a b) :=
    form.symm ▸ (continuous_subtype_val.mul continuous_const).add continuous_const
  exact isOpen_lt continuous_const cont

private theorem mem_closure_strict_segmentLevel {a b : ℝ} (aNZ : a ≠ 0) (bNZ : b ≠ 0)
    {t : unitInterval} (zero : segmentLevel a b t = 0) :
    t ∈ closure {u : unitInterval | 0 < segmentLevel a b u} := by
  have offStart : t ≠ 0 := fun eq => aNZ (by simpa [eq, segmentLevel] using zero)
  have offEnd : t ≠ 1 := fun eq => bNZ (by simpa [eq, segmentLevel] using zero)
  rcases lt_or_gt_of_ne (segmentLevel_endpoints_ne_of_zero aNZ zero) with up | down
  · have someLater : (Ioi t).Nonempty :=
      ⟨1, lt_of_le_of_ne t.property.2 (fun eq => offEnd (Subtype.ext eq))⟩
    have later : Ioi t ⊆ {u : unitInterval | 0 < segmentLevel a b u} := fun u hu =>
      zero ▸ segmentLevel_strictMono up hu
    exact closure_mono later (closure_Ioi' someLater ▸ self_mem_Ici)
  · have someEarlier : (Iio t).Nonempty :=
      ⟨0, lt_of_le_of_ne t.property.1 (fun eq => offStart (Subtype.ext eq.symm))⟩
    have earlier : Iio t ⊆ {u : unitInterval | 0 < segmentLevel a b u} := fun u hu =>
      zero ▸ segmentLevel_strictAnti down hu
    exact closure_mono earlier (closure_Iio' someEarlier ▸ self_mem_Iic)

private theorem exists_other_of_two_segmentLevels {a b c d : ℝ}
    (aNZ : a ≠ 0) (bNZ : b ≠ 0) (cNZ : c ≠ 0) (dNZ : d ≠ 0)
    {t : unitInterval} (left : 0 ≤ segmentLevel a b t) (right : 0 ≤ segmentLevel c d t)
    (noDouble : ¬ (segmentLevel a b t = 0 ∧ segmentLevel c d t = 0)) :
    ∃ u : unitInterval, u ≠ t ∧ 0 ≤ segmentLevel a b u ∧ 0 ≤ segmentLevel c d u := by
  rcases eq_or_lt_of_le left with zeroL | strictL
  · have strictR := lt_of_le_of_ne right (fun eq => noDouble ⟨zeroL.symm, eq.symm⟩)
    obtain ⟨u, hR, hL⟩ := mem_closure_iff.mp (mem_closure_strict_segmentLevel aNZ bNZ zeroL.symm)
      _ (isOpen_strict_segmentLevel c d) strictR
    refine ⟨u, ?_, le_of_lt hL, le_of_lt hR⟩
    intro same
    change 0 < segmentLevel a b u at hL
    rw [same] at hL
    exact ne_of_lt hL zeroL
  · rcases eq_or_lt_of_le right with zeroR | strictR
    · obtain ⟨u, hL, hR⟩ := mem_closure_iff.mp (mem_closure_strict_segmentLevel cNZ dNZ zeroR.symm)
        _ (isOpen_strict_segmentLevel a b) strictL
      refine ⟨u, ?_, le_of_lt hL, le_of_lt hR⟩
      intro same
      change 0 < segmentLevel c d u at hR
      rw [same] at hR
      exact ne_of_lt hR zeroR
    · let U := {u : unitInterval | 0 < segmentLevel a b u} ∩ {u | 0 < segmentLevel c d u}
      have openU : IsOpen U := (isOpen_strict_segmentLevel a b).inter (isOpen_strict_segmentLevel c d)
      have atT : t ∈ U := ⟨strictL, strictR⟩
      by_cases start : t = 0
      · have nonempty : (Ioi t).Nonempty := ⟨1, start.symm ▸ (zero_lt_one : (0 : unitInterval) < 1)⟩
        have close : t ∈ closure (Ioi t) := closure_Ioi' nonempty ▸ self_mem_Ici
        obtain ⟨u, hu, gt⟩ := mem_closure_iff.mp close U openU atT
        exact ⟨u, ne_of_gt gt, hu.1.le, hu.2.le⟩
      · have nonempty : (Iio t).Nonempty := ⟨0, lt_of_le_of_ne t.property.1 (fun eq => start (Subtype.ext eq.symm))⟩
        have close : t ∈ closure (Iio t) := closure_Iio' nonempty ▸ self_mem_Iic
        obtain ⟨u, hu, lt⟩ := mem_closure_iff.mp close U openU atT
        exact ⟨u, ne_of_lt lt, hu.1.le, hu.2.le⟩

private theorem segmentLevel_zero_at_interval_end {a b : ℝ} (nonzero : a ≠ 0)
    {lo hi t : unitInterval} (between : t ∈ Icc lo hi)
    (left : 0 ≤ segmentLevel a b lo) (right : 0 ≤ segmentLevel a b hi)
    (zero : segmentLevel a b t = 0) : t = lo ∨ t = hi := by
  rcases lt_or_gt_of_ne (segmentLevel_endpoints_ne_of_zero nonzero zero) with up | down
  · left
    exact between.1.antisymm' (le_of_not_gt fun lt =>
      (not_lt_of_ge left) (zero ▸ segmentLevel_strictMono up lt))
  · right
    exact between.2.antisymm (le_of_not_gt fun lt =>
      (not_lt_of_ge right) (zero ▸ segmentLevel_strictAnti down lt))

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFaceClipLevels {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {L R : Set (V × Geometry.Schreier.Vertex a)}

private def signedLevel (i : Bool) (x : ℝ) : ℝ := if i then x else -x

private theorem signedLevel_eq_zero (i : Bool) (x : ℝ) : signedLevel i x = 0 ↔ x = 0 := by
  cases i <;> simp [signedLevel]

private theorem level_preimage_faceArc (f : CoverCell v a 3) (x y : simplex f.base.val)
    (p : CutEdge v a L → EdgePosition) (i : Bool) (t : unitInterval) :
    signedLevel i (cutFaceLevel v a p f (simplexPath x y t)) =
      segmentLevel (signedLevel i (cutFaceLevel v a p f x)) (signedLevel i (cutFaceLevel v a p f y)) t := by
  rw [cutFaceLevel_simplexPath]
  cases i <;> simp [signedLevel, segmentLevel, AffineMap.lineMap_apply_ring]
  ring

/-- If the start of a straight face arc avoids a second track, the arc
meets that track at at most one parameter. -/
theorem faceArc_preimage_trace_subsingleton_of_start_avoid
    (f : CoverCell v a 3) (x y : simplex f.base.val) (q : CutEdge v a L → EdgePosition)
    (avoid : f.realization (by decide) x ∉ cutGeodesicTrace v a q) :
    ((fun t : unitInterval => f.realization (by decide) (simplexPath x y t)) ⁻¹'
      cutGeodesicTrace v a q).Subsingleton := by
  have nonzero : cutFaceLevel v a q f x ≠ 0 := fun zero =>
    avoid ((cutFaceLevel_eq_zero_iff v a q f x).mp zero)
  have eq : (fun t : unitInterval => f.realization (by decide) (simplexPath x y t)) ⁻¹'
      cutGeodesicTrace v a q =
        {t | segmentLevel (cutFaceLevel v a q f x) (cutFaceLevel v a q f y) t = 0} := by
    ext t
    change f.realization (by decide) (simplexPath x y t) ∈ cutGeodesicTrace v a q ↔ _ = 0
    simp only [← cutFaceLevel_eq_zero_iff, cutFaceLevel_simplexPath, segmentLevel, AffineMap.lineMap_apply_ring]
  rw [eq]
  exact segmentLevel_zero_subsingleton nonzero

/-- When the clipping tracks are disjoint and each avoids both ends
of the original face arc, a nonempty piece has positive parameter
length. Its contacts with either clipping track occur at its endpoints. -/
theorem faceArc_preimage_closed_sides_nontrivial_interval
    (f : CoverCell v a 3) (x y : simplex f.base.val)
    (q : CutEdge v a L → EdgePosition) (r : CutEdge v a R → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i j : Bool)
    (avoidX : f.realization (by decide) x ∉ cutGeodesicTrace v a q ∪ cutGeodesicTrace v a r)
    (avoidY : f.realization (by decide) y ∉ cutGeodesicTrace v a q ∪ cutGeodesicTrace v a r)
    (disjoint : Disjoint (cutGeodesicTrace v a q) (cutGeodesicTrace v a r)) :
    let arc := fun t : unitInterval => f.realization (by decide) (simplexPath x y t)
    let T := arc ⁻¹' (closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j)
    T = ∅ ∨ ∃ lo hi : unitInterval, lo < hi ∧ T = Icc lo hi ∧
      ∀ t ∈ T, arc t ∈ cutGeodesicTrace v a q ∪ cutGeodesicTrace v a r → t = lo ∨ t = hi := by
  let arc := fun t : unitInterval => f.realization (by decide) (simplexPath x y t)
  let T := arc ⁻¹' (closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j)
  let L₀ := signedLevel i (cutFaceLevel v a q f x)
  let L₁ := signedLevel i (cutFaceLevel v a q f y)
  let R₀ := signedLevel (!j) (cutFaceLevel v a r f x)
  let R₁ := signedLevel (!j) (cutFaceLevel v a r f y)
  let lhs := segmentLevel L₀ L₁
  let rhs := segmentLevel R₀ R₁
  let chart : CutChart v a := .face f
  have tests (t : unitInterval) : t ∈ T ↔ 0 ≤ lhs t ∧ 0 ≤ rhs t := by
    have levelL := level_preimage_faceArc f x y q i t
    have levelR := level_preimage_faceArc f x y r (!j) t
    change _ = lhs t at levelL
    change _ = rhs t at levelR
    rw [← levelL, ← levelR]
    change arc t ∈ closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j ↔ _
    rw [closure_cutGeodesicSide_eq_compl_opposite q dim]
    let u : chart.Param := simplexPath x y t
    change (¬ chart.realize u ∈ cutGeodesicSide v a q (!i) ∧
      ¬ chart.realize u ∈ cutGeodesicSide v a r j) ↔
        0 ≤ signedLevel i (chart.level q u) ∧ 0 ≤ signedLevel (!j) (chart.level r u)
    rw [realize_mem_cutGeodesicSide_iff v a q (!i) chart u, realize_mem_cutGeodesicSide_iff v a r j chart u]
    cases i <;> cases j <;> simp [signedLevel, onCutSide, not_lt]
  have zeroL (t : unitInterval) : lhs t = 0 ↔ arc t ∈ cutGeodesicTrace v a q := by
    have eq := level_preimage_faceArc f x y q i t
    change _ = lhs t at eq
    rw [← eq, signedLevel_eq_zero, cutFaceLevel_eq_zero_iff]
  have zeroR (t : unitInterval) : rhs t = 0 ↔ arc t ∈ cutGeodesicTrace v a r := by
    have eq := level_preimage_faceArc f x y r (!j) t
    change _ = rhs t at eq
    rw [← eq, signedLevel_eq_zero, cutFaceLevel_eq_zero_iff]
  have leftStart : L₀ ≠ 0 := fun eq => avoidX (Or.inl
    ((cutFaceLevel_eq_zero_iff v a q f x).mp ((signedLevel_eq_zero _ _).mp eq)))
  have leftEnd : L₁ ≠ 0 := fun eq => avoidY (Or.inl
    ((cutFaceLevel_eq_zero_iff v a q f y).mp ((signedLevel_eq_zero _ _).mp eq)))
  have rightStart : R₀ ≠ 0 := fun eq => avoidX (Or.inr
    ((cutFaceLevel_eq_zero_iff v a r f x).mp ((signedLevel_eq_zero _ _).mp eq)))
  have rightEnd : R₁ ≠ 0 := fun eq => avoidY (Or.inr
    ((cutFaceLevel_eq_zero_iff v a r f y).mp ((signedLevel_eq_zero _ _).mp eq)))
  change T = ∅ ∨ ∃ lo hi : unitInterval, lo < hi ∧ T = Icc lo hi ∧
    ∀ t ∈ T, arc t ∈ cutGeodesicTrace v a q ∪ cutGeodesicTrace v a r → t = lo ∨ t = hi
  rcases faceArc_preimage_closed_sides_eq_empty_or_Icc f x y q r dim i j with empty | ⟨lo, hi, ordered, interval⟩
  · exact Or.inl empty
  have description : T = Icc lo hi := interval
  have first := (tests lo).mp (show lo ∈ T by rw [description]; exact ⟨le_rfl, ordered⟩)
  have last := (tests hi).mp (show hi ∈ T by rw [description]; exact ⟨ordered, le_rfl⟩)
  have noDouble : ¬ (lhs lo = 0 ∧ rhs lo = 0) :=
    fun zeros => Set.disjoint_left.mp disjoint ((zeroL lo).mp zeros.1) ((zeroR lo).mp zeros.2)
  obtain ⟨u, different, uL, uR⟩ := exists_other_of_two_segmentLevels leftStart leftEnd rightStart rightEnd
    first.1 first.2 noDouble
  have hu : u ∈ Icc lo hi := description ▸ (tests u).mpr ⟨uL, uR⟩
  have strict : lo < hi := lt_of_le_of_ne ordered (fun same => different ((hu.2.trans_eq same.symm).antisymm hu.1))
  refine Or.inr ⟨lo, hi, strict, interval, fun t ht contact => ?_⟩
  have between : t ∈ Icc lo hi := description ▸ ht
  rcases contact with hit | hit
  · exact segmentLevel_zero_at_interval_end leftStart between first.1 last.1 ((zeroL t).mpr hit)
  · exact segmentLevel_zero_at_interval_end rightStart between first.2 last.2 ((zeroR t).mpr hit)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
