import WellNestedWordProblem.AnnulusSplitting.FaceArcMetric

/-! Return each part of the alternating boundary to its place on the
original fragment, then measure it in the cyclic chart of the cut. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped UpperHalfPlane ENNReal

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentFaceProjection {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}
variable {A : PositionedRegularCut v a} {i : Bool} {n : ℤ} {f : CoverCell v 1 3}

/-- Return the point on the translated piece to its parameter on the
initial fragment. -/
def ClippedOrbitFaceArc.initialPoint (B : ClippedOrbitFaceArc A g i n f) (t : unitInterval) :
    CosetCover v (1 : G) :=
  regularDeckHomeomorph v (g ^ n)⁻¹ (B.point t)

theorem ClippedOrbitFaceArc.initialPoint_mem (B : ClippedOrbitFaceArc A g i n f)
    {t : unitInterval} (inside : t ∈ Icc B.lo B.hi) :
    B.initialPoint t ∈ clippedShoreBoundary (A.geometricSideOrbit g i) 0 := by
  let S := A.geometricSideOrbit g i
  let back := regularDeckHomeomorph v (g ^ n)⁻¹
  have inPiece : B.point t ∈ clippedShoreBoundary S n := by
    have inFace : B.point t ∈ clippedShoreBoundary S n ∩ range (f.realization (by decide)) :=
      B.image_eq.symm ▸ mem_image_of_mem B.point inside
    exact inFace.1
  have slide (j : ℤ) (x : CosetCover v (1 : G)) : back x ∈ S (j + -n) ↔ x ∈ S j := by
    change regularDeckHomeomorph v (g ^ n)⁻¹ x ∈ S (j + -n) ↔ x ∈ S j
    rw [← zpow_neg]
    exact A.geometricSideOrbit_shift g i j (-n) x
  have initial := (clippedShoreBoundary_move S back slide n (B.point t)).mpr inPiece
  rw [add_neg_cancel] at initial
  exact initial

set_option maxHeartbeats 2300000 in
/-- After undoing the orbit translate and projecting to the cyclic
cut, a clipped piece has the same parameter interval and length.
That interval is contained in the projected initial fragment. -/
theorem ClippedOrbitFaceArc.exists_cyclic_cutGerm_lengthMeasure
    (B : ClippedOrbitFaceArc A g i n f)
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a) :
    let π := v.mapTotalSheet (identityCosetToCoset a)
    let back := regularDeckHomeomorph v (g ^ n)⁻¹
    let S := A.geometricSideOrbit g i
    ∃ h : CutGerm v a A.shore,
      h.face = (f.mapSheet (identityDeckSheet (g ^ n)⁻¹) (identityDeckSheet_action (g ^ n)⁻¹)).mapSheet
        (identityCosetToCoset a) (identityCosetToCoset_equivariant a) ∧
      (∀ t : unitInterval, π (back (B.point t)) = cutGermArc p h t) ∧
      Icc B.lo B.hi ⊆ cutGermArc p h ⁻¹' (π '' clippedShoreBoundary S 0) ∧
      cutGermLengthMeasure p h (Icc B.lo B.hi) = ENNReal.ofReal B.hyperbolicLength := by
  let π := v.mapTotalSheet (identityCosetToCoset a)
  let back := regularDeckHomeomorph v (g ^ n)⁻¹
  let S := A.geometricSideOrbit g i
  obtain ⟨k, face, parametrized⟩ := B.exists_cutGerm
  obtain ⟨l, face₀, deck⟩ := exists_project_cutGerm_realizeArc v
    (identityDeckSheet (g ^ n)⁻¹) (identityDeckSheet_action (g ^ n)⁻¹) A.positions k
  obtain ⟨h, face₁, down⟩ := exists_project_cutGerm_realizeArc v
    (identityCosetToCoset a) (identityCosetToCoset_equivariant a) p l
  have liftBack (t : unitInterval) : back (B.point t) = cutGermArc A.positions l t := by
    rw [parametrized]
    exact deck t
  have project (t : unitInterval) : π (back (B.point t)) = cutGermArc p h t := by
    rw [liftBack t, positions]
    exact down t
  have faceDown := face₁.trans
    (congrArg (LiftedCell.mapSheet (identityCosetToCoset a) (identityCosetToCoset_equivariant a))
      (face₀.trans (congrArg
        (LiftedCell.mapSheet (identityDeckSheet (g ^ n)⁻¹) (identityDeckSheet_action (g ^ n)⁻¹)) face)))
  have base := congrArg (fun c : CoverCell v a 3 => c.base) faceDown
  change h.face.base = f.base at base
  refine ⟨h, faceDown, project, ?_, ?_⟩
  · intro t ht
    exact ⟨B.initialPoint t, B.initialPoint_mem ht, project t⟩
  · have chart (t : unitInterval) :
        cutGermIdealArc p h t = faceIdealPoint f.base (B.point t).1.val (B.point_inTriangle t) := by
      apply coordinates_injective
      rw [coordinates_cutGermIdealArc, coordinates_faceIdealPoint, base, ← project t]
      rfl
    rw [cutGermLengthMeasure_Icc _ _ B.ordered.le, chart, chart]
    rfl

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
