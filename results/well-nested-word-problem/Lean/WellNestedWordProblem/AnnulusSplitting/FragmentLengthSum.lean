import WellNestedWordProblem.AnnulusSplitting.FragmentOverlap

/-! Sum the lengths of pieces in distinct chosen lifts, counting each
piece once in each orientation of its cyclic cut germ. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set MeasureTheory WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped ENNReal

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentLengthSum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}
variable {A : PositionedRegularCut v a} {i : Bool}

local notation "π(" b ")" => v.mapTotalSheet (identityCosetToCoset b)
local notation "down" => LiftedCell.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
local notation "Cover" => CosetCover v (1 : G)

private def orientedParameter (reversed : Bool) (t : unitInterval) : unitInterval :=
  if reversed then unitInterval.symm t else t

private theorem orientedParameter_mem_openInterval (reversed : Bool) {t : unitInterval}
    (inside : (t : ℝ) ∈ Ioo 0 1) : (orientedParameter reversed t : ℝ) ∈ Ioo 0 1 := by
  cases reversed
  · exact inside
  · change 1 - (t : ℝ) ∈ Ioo 0 1
    exact ⟨sub_pos.mpr inside.2, sub_lt_self _ inside.1⟩

private theorem unitInterval_mem_open_of_ne_ends {t : unitInterval} (left : t ≠ 0) (right : t ≠ 1) :
    (t : ℝ) ∈ Ioo 0 1 := by
  exact ⟨lt_of_le_of_ne t.property.1 (fun eq => left (Subtype.ext eq.symm)),
    lt_of_le_of_ne t.property.2 (fun eq => right (Subtype.ext eq))⟩

set_option maxHeartbeats 3500000 in
/-- Distinct chosen lifts of quotient faces spend at most the length
of the initial fragment. A null exceptional set may be removed before
requiring injectivity of projection on the fragment. -/
theorem sum_clippedOrbitFaceLengths_le_projectedCutLength
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (live : Function.Injective (fun k : ℤ => g ^ k))
    {I : Type*} [Fintype I] (f : I → CoverCell v 1 3) (fixed : Function.Injective (down ∘ f))
    (active : I → Finset ℤ) (arcs : ∀ j, ∀ n : active j, ClippedOrbitFaceArc A g i n.val (f j))
    (E : Set Cover) (inj : Set.InjOn π(a) (clippedShoreBoundary (A.geometricSideOrbit g i) 0 \ E))
    (null : ∀ h : CutGerm v a A.shore, cutGermLengthMeasure p h (cutGermArc p h ⁻¹' (π(a) '' E)) = 0) :
    ∑ j, ∑ n : active j, (arcs j n).hyperbolicLength ≤
      projectedCutLength A.finiteCut p (clippedShoreBoundary (A.geometricSideOrbit g i) 0) := by
  classical
  let F := clippedShoreBoundary (A.geometricSideOrbit g i) 0
  let J := Σ j : I, ↑(active j)
  let B (j : J) := arcs j.1 j.2
  have charts (j : J) : ∃ h : CutGerm v a A.shore,
      (∀ t : unitInterval, π(a) ((B j).initialPoint t) = cutGermArc p h t) ∧
      cutGermLengthMeasure p h (Icc (B j).lo (B j).hi) = ENNReal.ofReal (B j).hyperbolicLength := by
    obtain ⟨h, _, project, _, measured⟩ := (B j).exists_cyclic_cutGerm_lengthMeasure positions
    exact ⟨h, project, measured⟩
  choose germ project measured using charts
  let H := J × Bool
  let arc (j : H) := if j.2 then (cutNormalType v a A.shore).other (germ j.1) else germ j.1
  let lo (j : H) := if j.2 then unitInterval.symm (B j.1).hi else (B j.1).lo
  let hi (j : H) := if j.2 then unitInterval.symm (B j.1).lo else (B j.1).hi
  let len (j : H) := (B j.1).hyperbolicLength
  have ordered (j : H) : lo j ≤ hi j := by
    obtain ⟨j, rev⟩ := j
    cases rev
    · exact (B j).ordered.le
    · exact sub_le_sub_left (show ((B j).lo : ℝ) ≤ (B j).hi from (B j).ordered.le) 1
  have measure (j : H) : cutGermLengthMeasure p (arc j) (Icc (lo j) (hi j)) = ENNReal.ofReal (len j) := by
    obtain ⟨j, rev⟩ := j
    cases rev
    · exact measured j
    · exact (cutGermLengthMeasure_Icc_other p (germ j) (B j).ordered.le).trans (measured j)
  have fits (j : H) {t : unitInterval} (inside : t ∈ Icc (lo j) (hi j)) :
      orientedParameter j.2 t ∈ Icc (B j.1).lo (B j.1).hi := by
    obtain ⟨j, rev⟩ := j
    cases rev
    · exact inside
    · obtain ⟨low, high⟩ := inside
      change 1 - ((B j).hi : ℝ) ≤ (t : ℝ) at low
      change (t : ℝ) ≤ 1 - ((B j).lo : ℝ) at high
      refine ⟨?_, ?_⟩
      · change ((B j).lo : ℝ) ≤ 1 - (t : ℝ)
        linarith only [high]
      · change 1 - (t : ℝ) ≤ ((B j).hi : ℝ)
        linarith only [low]
  have realizes (j : H) (t : unitInterval) :
      π(a) ((B j.1).initialPoint (orientedParameter j.2 t)) = cutGermArc p (arc j) t := by
    obtain ⟨j, rev⟩ := j
    cases rev
    · exact project j t
    · change π(a) ((B j).initialPoint (unitInterval.symm t)) =
        cutGermArc p ((cutNormalType v a A.shore).other (germ j)) t
      rw [cutGermArc_other]
      exact project j (unitInterval.symm t)
  have fitsProjection (j : H) : Icc (lo j) (hi j) ⊆ cutGermArc p (arc j) ⁻¹' (π(a) '' F) := by
    intro t ht
    exact ⟨_, (B j.1).initialPoint_mem (fits j ht), realizes j t⟩
  have overlap {j k : H} (different : j ≠ k) (same : arc j = arc k) :
      cutGermLengthMeasure p (arc j) (Icc (lo j) (hi j) ∩ Icc (lo k) (hi k)) = 0 := by
    let bad := cutGermArc p (arc j) ⁻¹' (π(a) '' E)
    have nullBad : cutGermLengthMeasure p (arc j) (bad ∪ ({0} ∪ {1})) = 0 :=
      measure_union_null (null (arc j))
        (measure_union_null (cutGermLengthMeasure_singleton p (arc j) 0)
          (cutGermLengthMeasure_singleton p (arc j) 1))
    apply measure_mono_null _ nullBad
    intro t ht
    by_contra outside
    have notBad : t ∉ bad := fun hit => outside (Or.inl hit)
    have openT := unitInterval_mem_open_of_ne_ends
      (fun eq => outside (Or.inr (Or.inl eq))) (fun eq => outside (Or.inr (Or.inr eq)))
    let x := (B j.1).initialPoint (orientedParameter j.2 t)
    let y := (B k.1).initialPoint (orientedParameter k.2 t)
    have sameY : π(a) y = cutGermArc p (arc j) t := by rw [same]; exact realizes k t
    have xGood : x ∈ F \ E := ⟨(B j.1).initialPoint_mem (fits j ht.1),
      fun hit => notBad ⟨x, hit, realizes j t⟩⟩
    have yGood : y ∈ F \ E := ⟨(B k.1).initialPoint_mem (fits k ht.2),
      fun hit => notBad ⟨y, hit, sameY⟩⟩
    have hit : x = y := inj xGood yGood ((realizes j t).trans sameY.symm)
    have faceAndIndex := (B j.1).face_and_index_eq_of_initialPoint_eq (B k.1) live
      (fun face => congrArg f (fixed face))
      (orientedParameter_mem_openInterval j.2 openT) (orientedParameter_mem_openInterval k.2 openT) hit
    obtain ⟨j, r⟩ := j
    obtain ⟨k, s⟩ := k
    obtain ⟨j, n⟩ := j
    obtain ⟨k, m⟩ := k
    have face : j = k := fixed (congrArg down faceAndIndex.1)
    subst k
    have index : n = m := Subtype.ext faceAndIndex.2
    subst m
    cases r <;> cases s
    · exact different rfl
    · exact (cutNormalType v a A.shore).other_ne _ same.symm
    · exact (cutNormalType v a A.shore).other_ne _ same
    · exact different rfl
  have bound := sum_length_le_two_mul_projectedCutLength A.finiteCut p F arc lo hi len
    (fun j => (B j.1).hyperbolicLength_pos.le) ordered measure fitsProjection (fun {j k} ne eq => overlap (j := j) (k := k) ne eq)
  have countedTwice : ∑ j : H, len j = 2 * ∑ j, ∑ n : active j, (arcs j n).hyperbolicLength := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, len, ← two_mul, ← Finset.mul_sum, B]
    dsimp only [J]
    rw [Fintype.sum_sigma]
  rw [countedTwice] at bound
  linarith

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
