import WellNestedWordProblem.AnnulusSplitting.FragmentSubarcLength
import WellNestedWordProblem.AnnulusSplitting.NestedGeometricSides
import WellNestedWordProblem.AnnulusSplitting.FrontierPowers

/-! The part of a track arc in a closed fragment is an interval in the
original affine parameter. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentArcIntervals {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S L R : Set (V × Geometry.Schreier.Vertex a)}

private theorem ordConnected_faceArc_preimage_compl_side
    (f : CoverCell v a 3) (x y : simplex f.base.val)
    (q : CutEdge v a L → EdgePosition) (i : Bool) :
    OrdConnected ((fun t : unitInterval => f.realization (by decide) (simplexPath x y t)) ⁻¹'
      (cutGeodesicSide v a q i)ᶜ) := by
  let c : CutChart v a := .face f
  let level (t : unitInterval) := (1 - (t : ℝ)) * c.level q x + (t : ℝ) * c.level q y
  have same (t : unitInterval) : f.realization (by decide) (simplexPath x y t) ∉ cutGeodesicSide v a q i ↔
      ¬ onCutSide i (level t) := by
    let u : c.Param := simplexPath x y t
    have affine : c.level q u = level t := cutFaceLevel_simplexPath v a q f x y t
    change c.realize u ∉ cutGeodesicSide v a q i ↔ ¬ onCutSide i (level t)
    rw [realize_mem_cutGeodesicSide_iff v a q i c u, affine]
  have ordered {s u t : unitInterval} (between : u ∈ Icc s t) :
      level s ≤ level u ∧ level u ≤ level t ∨ level t ≤ level u ∧ level u ≤ level s := by
    have le₁ : (s : ℝ) ≤ (u : ℝ) := between.1
    have le₂ : (u : ℝ) ≤ (t : ℝ) := between.2
    rcases le_total (c.level q x) (c.level q y) with forward | backward
    · left
      unfold level
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr le₁) (sub_nonneg.mpr forward)]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr le₂) (sub_nonneg.mpr forward)]
    · right
      unfold level
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr le₂) (sub_nonneg.mpr backward)]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr le₁) (sub_nonneg.mpr backward)]
  refine ⟨fun {s} left {t} right u between => ?_⟩
  have left := (same s).mp left
  have right := (same t).mp right
  apply (same u).mpr
  cases i
  · change ¬ level s < 0 at left
    change ¬ level t < 0 at right
    change ¬ level u < 0
    exact not_lt.mpr ((ordered between).elim (fun h => (not_lt.mp left).trans h.1)
      (fun h => (not_lt.mp right).trans h.1))
  · change ¬ 0 < level s at left
    change ¬ 0 < level t at right
    change ¬ 0 < level u
    exact not_lt.mpr ((ordered between).elim (fun h => h.2.trans (not_lt.mp right))
      (fun h => h.2.trans (not_lt.mp left)))

/-- Intersecting a straight path in one face with a closed side and
the complement of an open side gives an empty set or a closed interval. -/
theorem faceArc_preimage_closed_sides_eq_empty_or_Icc
    (f : CoverCell v a 3) (x y : simplex f.base.val)
    (q : CutEdge v a L → EdgePosition) (r : CutEdge v a R → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i j : Bool) :
    let arc := fun t : unitInterval => f.realization (by decide) (simplexPath x y t)
    let T := arc ⁻¹' (closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j)
    T = ∅ ∨ ∃ s t : unitInterval, s ≤ t ∧ T = Icc s t := by
  let arc := fun t : unitInterval => f.realization (by decide) (simplexPath x y t)
  let U := arc ⁻¹' (cutGeodesicSide v a q (!i))ᶜ
  let W := arc ⁻¹' (cutGeodesicSide v a r j)ᶜ
  have eq : arc ⁻¹' (closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j) = U ∩ W := by
    rw [closure_cutGeodesicSide_eq_compl_opposite q dim]
    rfl
  change arc ⁻¹' _ = ∅ ∨ ∃ s t : unitInterval, s ≤ t ∧ arc ⁻¹' _ = Icc s t
  rw [eq]
  have continuousArc : Continuous arc := (f.realization (by decide)).continuous.comp (simplexPath x y).continuous
  have closedU : IsClosed U :=
    (isOpen_cutGeodesicSide v a q dim (!i)).isClosed_compl.preimage continuousArc
  have closedW : IsClosed W :=
    (isOpen_cutGeodesicSide v a r dim j).isClosed_compl.preimage continuousArc
  have compact := (closedU.inter closedW).isCompact
  have connected : OrdConnected (U ∩ W) :=
    (ordConnected_faceArc_preimage_compl_side f x y q (!i)).inter
      (ordConnected_faceArc_preimage_compl_side f x y r j)
  by_cases nonempty : (U ∩ W).Nonempty
  · obtain ⟨s, hs⟩ := compact.exists_isLeast nonempty
    obtain ⟨t, ht⟩ := compact.exists_isGreatest nonempty
    exact Or.inr ⟨s, t, hs.2 ht.1, Subset.antisymm (fun u hu => ⟨hs.2 hu, ht.2 hu⟩)
      (connected.out' hs.1 ht.1)⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp nonempty)

/-- Clipping a single track arc between a closed side and the complement
of an open side leaves either an empty set or one closed subarc. -/
theorem cutGermArc_preimage_closed_fragment_eq_empty_or_Icc
    (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (q : CutEdge v a L → EdgePosition) (r : CutEdge v a R → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i j : Bool) :
    let T := cutGermArc p g ⁻¹' (cutGeodesicTrace v a p ∩
      (closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j))
    T = ∅ ∨ ∃ s t : unitInterval, s ≤ t ∧ T = Icc s t := by
  obtain ⟨x, y, arc⟩ := (cutNormalType v a S).exists_realizeArc_eq_realization_simplexPath
    (projectivePositions (fun e => cutCoordinate v a e (p e))) g
  let B := closure (cutGeodesicSide v a q i) \ cutGeodesicSide v a r j
  have eq : cutGermArc p g ⁻¹' (cutGeodesicTrace v a p ∩ B) =
      (fun t : unitInterval => g.face.realization (by decide) (simplexPath x y t)) ⁻¹' B := by
    ext t
    change (cutGermArc p g t ∈ cutGeodesicTrace v a p ∧ cutGermArc p g t ∈ B) ↔
      g.face.realization (by decide) (simplexPath x y t) ∈ B
    rw [show g.face.realization (by decide) (simplexPath x y t) = cutGermArc p g t from arc t]
    exact and_iff_right (cutGermArc_mem_cutGeodesicTrace p g t)
  change cutGermArc p g ⁻¹' (cutGeodesicTrace v a p ∩ B) = ∅ ∨
    ∃ s t : unitInterval, s ≤ t ∧ cutGermArc p g ⁻¹' (cutGeodesicTrace v a p ∩ B) = Icc s t
  rw [eq]
  exact faceArc_preimage_closed_sides_eq_empty_or_Icc g.face x y q r dim i j

local notation "Cover" => CosetCover v (1 : G)

omit [Fintype V] [DecidableEq V] in
private theorem translateVertex_zpow_injective {b : G} (live : Function.Injective (fun n : ℤ => b ^ n))
    (x : V × Geometry.Schreier.Vertex (1 : G)) :
    Function.Injective (fun n : ℤ => translateVertex (b ^ n) x) := by
  intro m n eq
  have labels := congrArg (fun y : V × Geometry.Schreier.Vertex (1 : G) => y.2.out) eq
  change (translateVertex (b ^ m) x).2.out = (translateVertex (b ^ n) x).2.out at labels
  rw [translated_vertex_out, translated_vertex_out] at labels
  exact live (mul_right_cancel labels)

/-- A compact set meets only finitely many translates of one lifted
arc by an infinite cyclic group. -/
theorem finite_deck_powers_meeting_cutGermArc {b : G}
    (live : Function.Injective (fun n : ℤ => b ^ n))
    {T : Set (V × Geometry.Schreier.Vertex (1 : G))} (p : CutEdge v 1 T → EdgePosition) (g : CutGerm v 1 T)
    {C : Set Cover} (compact : IsCompact C) :
    {n : ℤ | ∃ t : unitInterval, regularDeckHomeomorph v (b ^ n) (cutGermArc p g t) ∈ C}.Finite := by
  obtain ⟨F, covers⟩ := finite_active_vertices v 1 compact
  let vertex := liftedCellVertex v 1 g.face
  let visit (i : g.face.base.val) := (fun n : ℤ => translateVertex (b ^ n) (vertex i)) ⁻¹' (F : Set _)
  have small (i : g.face.base.val) : (visit i).Finite :=
    F.finite_toSet.preimage (translateVertex_zpow_injective live (vertex i)).injOn
  apply (Set.finite_iUnion small).subset
  rintro n ⟨t, ht⟩
  obtain ⟨y, hy, active⟩ := covers _ ht
  let x := translateVertex (b ^ n)⁻¹ y
  have back : translateVertex (b ^ n) x = y := by
    change translateVertex (b ^ n) (translateVertex (b ^ n)⁻¹ y) = y
    rw [← translateVertex_mul, mul_inv_cancel, translateVertex_one]
  have original := (activeVertex_map_deck_iff v (b ^ n) (cutGermArc p g t) x).mp (back ▸ active)
  obtain ⟨s, u, coords⟩ := (cutNormalType v 1 T).exists_realizeArc_eq_realization_simplexPath
    (projectivePositions (fun e => cutCoordinate v 1 e (p e))) g
  have here : g.face.realization (by decide) (simplexPath s u t) = cutGermArc p g t := coords t
  have atFace : g.face.HasVertex x :=
    hasVertex_of_active_in_chart v 1 (by decide) (here.symm ▸ original)
  let i : g.face.base.val := ⟨x.1, atFace.member⟩
  have same : vertex i = x := Prod.ext rfl atFace.sheet
  exact mem_iUnion.mpr ⟨i, show translateVertex (b ^ n) (vertex i) ∈ F by rw [same, back]; exact hy⟩

/-- The length of a projected compact fragment can be computed using
only finitely many deck translates in any downstairs arc chart. -/
theorem exists_lift_cutGerm_preimage_eq_finset_iUnion (p : CutEdge v a S → EdgePosition)
    (g : CutGerm v a S) (live : Function.Injective (fun n : ℤ => a ^ n))
    {C : Set Cover} (compact : IsCompact C) :
    let q := p ∘ projectRegularCutEdge v a
    ∃ (h : CutGerm v 1 (regularCutSide v a S)) (F : Finset ℤ),
      cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' C) =
        ⋃ k ∈ F, (fun t => regularDeckHomeomorph v (a ^ k) (cutGermArc q h t)) ⁻¹' C := by
  let q := p ∘ projectRegularCutEdge v a
  obtain ⟨h, preimage⟩ := exists_lift_cutGerm_preimage_eq_iUnion p g C
  let finite := finite_deck_powers_meeting_cutGermArc live q h compact
  refine ⟨h, finite.toFinset, ?_⟩
  rw [preimage]
  ext t
  constructor
  · intro ht
    obtain ⟨k, hit⟩ := mem_iUnion.mp ht
    exact mem_iUnion₂.mpr ⟨k, finite.mem_toFinset.mpr ⟨t, hit⟩, hit⟩
  · intro ht
    obtain ⟨k, _, hit⟩ := mem_iUnion₂.mp ht
    exact mem_iUnion.mpr ⟨k, hit⟩

/-- The part of a downstairs arc contributed by a compact closed
fragment of its regular lift is a finite union of closed intervals. -/
theorem cutGermArc_preimage_image_closed_fragment_eq_finset_iUnion_Icc
    (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    {U W : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (q : CutEdge v 1 U → EdgePosition) (r : CutEdge v 1 W → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i j : Bool)
    (compact : IsCompact (cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) ∩
      (closure (cutGeodesicSide v 1 q i) \ cutGeodesicSide v 1 r j))) :
    let C := cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) ∩
      (closure (cutGeodesicSide v 1 q i) \ cutGeodesicSide v 1 r j)
    ∃ (F : Finset ℤ) (lo hi : ℤ → unitInterval),
      cutGermArc p g ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' C) =
        ⋃ k ∈ F, Icc (lo k) (hi k) := by
  let pUp := p ∘ projectRegularCutEdge v a
  let Z := cutGeodesicTrace v 1 pUp
  let B := closure (cutGeodesicSide v 1 q i) \ cutGeodesicSide v 1 r j
  let C := Z ∩ B
  let π := v.mapTotalSheet (identityCosetToCoset a)
  obtain ⟨h, F, preimage⟩ := exists_lift_cutGerm_preimage_eq_finset_iUnion p g live compact
  obtain ⟨x, y, arc⟩ := (cutNormalType v 1 (regularCutSide v a S)).exists_realizeArc_eq_realization_simplexPath
    (projectivePositions (fun e => cutCoordinate v 1 e (pUp e))) h
  have interval (k : ℤ) : ∃ s t : unitInterval,
      (fun u => regularDeckHomeomorph v (a ^ k) (cutGermArc pUp h u)) ⁻¹' C = Icc s t := by
    let D := regularDeckHomeomorph v (a ^ k)
    let deck := identityDeckSheet (a ^ k)
    let action := identityDeckSheet_action (a ^ k)
    let f := h.face.mapSheet deck action
    have atFace (u : unitInterval) : f.realization (by decide) (simplexPath x y u) = D (cutGermArc pUp h u) := by
      change _ = v.mapTotalSheet deck (cutGermArc pUp h u)
      rw [← v.mapTotalSheet_realization deck action h.face (by decide) (simplexPath x y u)]
      exact congrArg (v.mapTotalSheet deck) (arc u)
    have onTrace (u : unitInterval) : D (cutGermArc pUp h u) ∈ Z := by
      have original := cutGermArc_mem_cutGeodesicTrace pUp h u
      have same : π (cutGermArc pUp h u) = π (D (cutGermArc pUp h u)) :=
        (mapTotalSheet_identityCosetToCoset_equal_iff a _ _).mpr ⟨k, rfl⟩
      change _ ∈ cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) at original ⊢
      rw [← cutGeodesicTrace_preimage_identity] at original ⊢
      change π (cutGermArc pUp h u) ∈ cutGeodesicTrace v a p at original
      change π (D (cutGermArc pUp h u)) ∈ cutGeodesicTrace v a p
      rw [← same]
      exact original
    have eq : (fun u => D (cutGermArc pUp h u)) ⁻¹' C =
        (fun u : unitInterval => f.realization (by decide) (simplexPath x y u)) ⁻¹' B := by
      ext u
      change (_ ∈ Z ∧ _ ∈ B) ↔ f.realization (by decide) (simplexPath x y u) ∈ B
      rw [atFace u]
      exact and_iff_right (onTrace u)
    rw [eq]
    rcases faceArc_preimage_closed_sides_eq_empty_or_Icc f x y q r dim i j with empty | ⟨s, t, _, same⟩
    · exact ⟨1, 0, empty.trans (Icc_eq_empty_of_lt (zero_lt_one : (0 : unitInterval) < 1)).symm⟩
    · exact ⟨s, t, same⟩
  choose lo hi intervals using interval
  refine ⟨F, lo, hi, ?_⟩
  change cutGermArc p g ⁻¹' (π '' C) = _
  calc
    _ = ⋃ k ∈ F, (fun u => regularDeckHomeomorph v (a ^ k) (cutGermArc pUp h u)) ⁻¹' C := preimage
    _ = _ := by simp_rw [intervals]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
