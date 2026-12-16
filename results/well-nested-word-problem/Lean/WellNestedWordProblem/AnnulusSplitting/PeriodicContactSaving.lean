import WellNestedWordProblem.AnnulusSplitting.CutJointStationarity
import WellNestedWordProblem.AnnulusSplitting.AffineSideContact
import WellNestedWordProblem.AnnulusSplitting.ContactBranch
import WellNestedWordProblem.AnnulusSplitting.FaceArcMetric
import WellNestedWordProblem.AnnulusSplitting.TransverseDeckPositions

/-! A contact of two deck translates can be separated with a first-order
local length saving if the incident chords have different far endpoints. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped UpperHalfPlane Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicContactSaving {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

omit [Fintype V] in
private theorem idealSide_congr {f f' : Cell K 3} {e e' : Cell K 2}
    (face : f = f') (edge : e = e') (he : cellIncidence e f) (he' : cellIncidence e' f') :
    idealSide f e he = idealSide f' e' he' := by
  subst f' e'
  rfl

private def cutGermSide {U : Set (V × Geometry.Schreier.Vertex (1 : G))} (g : CutGerm v 1 U) : DirectedSide :=
  idealSide g.face.base (cutEdgeCell v 1 U g.vertex).base g.property.base_subset

omit [Fintype V] in
private theorem cutGermSide_eq_of_face_edge {L R : Set (V × Geometry.Schreier.Vertex (1 : G))}
    {g : CutGerm v 1 L} {j : CutGerm v 1 R} (commonFace : g.face = j.face)
    (commonEdge : cutEdgeCell v 1 L g.vertex = cutEdgeCell v 1 R j.vertex) :
    cutGermSide g = cutGermSide j :=
  idealSide_congr (congrArg LiftedCell.base commonFace) (congrArg LiftedCell.base commonEdge)
    g.property.base_subset j.property.base_subset

omit [Fintype V] in
private theorem cutGermSide_ne_other {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (g : CutGerm v 1 U) :
    (cutGermSide g).side ≠ (cutGermSide ((cutNormalType v 1 U).other g)).side := by
  let typ := cutNormalType v 1 U
  let d := typ.other g
  have different : (cutEdgeCell v 1 U g.vertex).base ≠ (cutEdgeCell v 1 U d.vertex).base := by
    intro same
    exact typ.other_edge g (eq_of_same_base_incident (by decide) (typ.other_incidence g) g.property same.symm)
  have partner : cutGermSide d =
      idealSide g.face.base (cutEdgeCell v 1 U d.vertex).base (typ.other_incidence g).base_subset :=
    idealSide_congr (congrArg LiftedCell.base (typ.other_face g)) rfl d.property.base_subset _
  change (cutGermSide g).side ≠ (cutGermSide d).side
  rw [partner]
  exact idealSide_side_ne_of_edge_ne g.property.base_subset (typ.other_incidence g).base_subset different

omit [Fintype V] in
/-- In a common face, a strict saving from exchanging the marked
points on the initial edge certifies a transverse crossing of the two
specified germs. -/
theorem cutGermChordsCross_of_exchange_shorter
    {L R : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (p : CutEdge v 1 L → EdgePosition) (q : CutEdge v 1 R → EdgePosition)
    (g : CutGerm v 1 L) (j : CutGerm v 1 R)
    (commonFace : g.face = j.face)
    (commonEdge : cutEdgeCell v 1 L g.vertex = cutEdgeCell v 1 R j.vertex)
    (shorter : dist (cutGermPoint v 1 q j) (cutGermPoint v 1 p ((cutNormalType v 1 L).other g)) +
        dist (cutGermPoint v 1 p g) (cutGermPoint v 1 q ((cutNormalType v 1 R).other j)) <
      dist (cutGermPoint v 1 p g) (cutGermPoint v 1 p ((cutNormalType v 1 L).other g)) +
        dist (cutGermPoint v 1 q j) (cutGermPoint v 1 q ((cutNormalType v 1 R).other j))) :
    ChordsCross (cutGermPoint v 1 p g) (cutGermPoint v 1 p ((cutNormalType v 1 L).other g))
      (cutGermPoint v 1 q j) (cutGermPoint v 1 q ((cutNormalType v 1 R).other j)) := by
  let g' := (cutNormalType v 1 L).other g
  let j' := (cutNormalType v 1 R).other j
  have sameSide : cutGermSide g = cutGermSide j := cutGermSide_eq_of_face_edge commonFace commonEdge
  let x := cutCoordinate v 1 g.vertex (p g.vertex)
  let y := cutCoordinate v 1 j.vertex (q j.vertex)
  let u := cutCoordinate v 1 g'.vertex (p g'.vertex)
  let w := cutCoordinate v 1 j'.vertex (q j'.vertex)
  change dist ((cutGermSide j).point y) ((cutGermSide g').point u) +
      dist ((cutGermSide g).point x) ((cutGermSide j').point w) <
    dist ((cutGermSide g).point x) ((cutGermSide g').point u) +
      dist ((cutGermSide j).point y) ((cutGermSide j').point w) at shorter
  change ChordsCross ((cutGermSide g).point x) ((cutGermSide g').point u)
    ((cutGermSide j).point y) ((cutGermSide j').point w)
  rw [← sameSide] at shorter ⊢
  have left : (cutGermSide g).side ≠ (cutGermSide g').side := cutGermSide_ne_other g
  have right : (cutGermSide g).side ≠ (cutGermSide j').side := sameSide.symm ▸ cutGermSide_ne_other j
  exact chordsCross_of_exchange_shorter left right shorter


variable (h : G)

local notation "U" => regularCutSide v a S
local notation "W" => (translateVertex h ⁻¹' U)
local notation "π" => projectRegularCutEdge v a
local notation "E" => sheetCutEdgeEquiv v 1 (identityDeckSheet h) (identityDeckSheet_action h) (S := U)

omit [Fintype V] in
private theorem cutGermPoint_projectRegular (p : CutEdge v a S → EdgePosition) (g : CutGerm v 1 U) :
    cutGermPoint v 1 (p ∘ π) g = (cutGermSide g).pointAtArclength (cutArclength p (π g.vertex)) := by
  have coord : cutCoordinate v 1 g.vertex (p (π g.vertex)) =
      cutCoordinate v a (π g.vertex) (p (π g.vertex)) :=
    cutCoordinate_mapSheet v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) g.vertex _
  simp only [cutGermPoint, cutGermSide, DirectedSide.pointAtArclength, cutArclength,
    positionAtArclength_sideCoordinate, Function.comp_apply, coord]

omit [Fintype V] in
private theorem cutGermPoint_deckProjectRegular (p : CutEdge v a S → EdgePosition) (g : CutGerm v 1 W) :
    cutGermPoint v 1 ((p ∘ π) ∘ E) g = (cutGermSide g).pointAtArclength (cutArclength p (π (E g.vertex))) := by
  have coord : cutCoordinate v 1 g.vertex (p (π (E g.vertex))) =
      cutCoordinate v 1 (E g.vertex) (p (π (E g.vertex))) :=
    cutCoordinate_sheetCutEdgeEquiv v 1 (identityDeckSheet h) (identityDeckSheet_action h) g.vertex _
  have project : cutCoordinate v 1 (E g.vertex) (p (π (E g.vertex))) =
      cutCoordinate v a (π (E g.vertex)) (p (π (E g.vertex))) :=
    cutCoordinate_mapSheet v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) (E g.vertex) _
  change (cutGermSide g).point (cutCoordinate v 1 g.vertex (p (π (E g.vertex)))) =
    (cutGermSide g).point (positionAtArclength (cutArclength p (π (E g.vertex))))
  rw [coord, project, cutArclength, positionAtArclength_sideCoordinate]

/-- At a shared endpoint of two periodic chords with distinct other
endpoints, there are generic paired motions for which switching the
chords there saves more than the full increase in one period downstairs. -/
theorem ShortestCut.exists_affine_perturbation_with_deck_contact_saving
    (m : ShortestCut v a S) (outside : ∀ k : ℤ, a ^ k ≠ h)
    (g : CutGerm v 1 U) (j : CutGerm v 1 W)
    (commonFace : g.face = j.face)
    (commonEdge : cutEdgeCell v 1 U g.vertex = cutEdgeCell v 1 W j.vertex)
    (meeting : cutGermPoint v 1 (m.positions ∘ π) g = cutGermPoint v 1 ((m.positions ∘ π) ∘ E) j)
    (departing : cutGermPoint v 1 (m.positions ∘ π) ((cutNormalType v 1 U).other g) ≠
      cutGermPoint v 1 ((m.positions ∘ π) ∘ E) ((cutNormalType v 1 W).other j)) :
    ∃ (velocity : CutEdge v a S → ℝ) (margin : ℝ), Function.Injective velocity ∧ 0 < margin ∧
      ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
        let p := affineCutPositions m.positions velocity t
        let x := cutGermPoint v 1 (p ∘ π) g
        let y := cutGermPoint v 1 ((p ∘ π) ∘ E) j
        let u := cutGermPoint v 1 (p ∘ π) ((cutNormalType v 1 U).other g)
        let w := cutGermPoint v 1 ((p ∘ π) ∘ E) ((cutNormalType v 1 W).other j)
        Function.Injective (fun e => cutCoordinate v a e (p e)) ∧
        (cutTotalLength v a m.cut p - cutTotalLength v a m.cut m.positions) + margin * t <
          (dist x u + dist y w) - (dist y u + dist x w) := by
  let g' := (cutNormalType v 1 U).other g
  let j' := (cutNormalType v 1 W).other j
  have sameSide : cutGermSide g = cutGermSide j := cutGermSide_eq_of_face_edge commonFace commonEdge
  have near : cutArclength m.positions (π g.vertex) = cutArclength m.positions (π (E j.vertex)) := by
    rw [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, ← sameSide] at meeting
    exact (cutGermSide g).pointAtArclength_injective meeting
  have far : (cutGermSide g').pointAtArclength (cutArclength m.positions (π g'.vertex)) ≠
      (cutGermSide j').pointAtArclength (cutArclength m.positions (π (E j'.vertex))) := by
    simpa only [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, g', j'] using departing
  have left : (cutGermSide g).side ≠ (cutGermSide g').side := cutGermSide_ne_other g
  have right : (cutGermSide g).side ≠ (cutGermSide j').side := sameSide.symm ▸ cutGermSide_ne_other j
  have markers : π g.vertex ≠ π (E j.vertex) :=
    projected_cutEdge_ne_deck_image_of_shared_cell h outside g.vertex j.vertex commonEdge
  obtain ⟨velocity, margin, injective, positive, helps⟩ :=
    m.exists_affine_perturbation_with_contact_saving (π g.vertex) (π (E j.vertex))
      (π g'.vertex) (π (E j'.vertex)) markers left right near far
  refine ⟨velocity, margin, injective, positive, ?_⟩
  simpa only [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, ← sameSide, chordLengthAtArclength,
    g', j'] using helps


omit [Fintype V] in
private theorem cutGermPoint_affine_projectRegular (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (t : ℝ) (g : CutGerm v 1 U) :
    cutGermPoint v 1 (affineCutPositions p velocity t ∘ π) g =
      (cutGermSide g).affinePoint (cutArclength p (π g.vertex)) (velocity (π g.vertex)) t := by
  rw [cutGermPoint_projectRegular, cutArclength_affineCutPositions, DirectedSide.affinePoint]

omit [Fintype V] in
private theorem cutGermPoint_affine_deckProjectRegular (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (t : ℝ) (g : CutGerm v 1 W) :
    cutGermPoint v 1 ((affineCutPositions p velocity t ∘ π) ∘ E) g =
      (cutGermSide g).affinePoint (cutArclength p (π (E g.vertex))) (velocity (π (E g.vertex))) t := by
  rw [cutGermPoint_deckProjectRegular, cutArclength_affineCutPositions, DirectedSide.affinePoint]

set_option maxHeartbeats 1800000 in
/-- The generic affine perturbation of a departing periodic contact
gives short probes on both incident chords. Their saving exceeds the
increase of the actual shortest period, with one margin independent of
which directions the two clipped arcs retain. -/
theorem ShortestCut.eventually_deck_contact_corner_probes
    (m : ShortestCut v a S) (outside : ∀ k : ℤ, a ^ k ≠ h)
    (g : CutGerm v 1 U) (j : CutGerm v 1 W)
    (commonFace : g.face = j.face)
    (commonEdge : cutEdgeCell v 1 U g.vertex = cutEdgeCell v 1 W j.vertex)
    (meeting : cutGermPoint v 1 (m.positions ∘ π) g = cutGermPoint v 1 ((m.positions ∘ π) ∘ E) j)
    (departing : cutGermPoint v 1 (m.positions ∘ π) ((cutNormalType v 1 U).other g) ≠
      cutGermPoint v 1 ((m.positions ∘ π) ∘ E) ((cutNormalType v 1 W).other j))
    (velocity : CutEdge v a S → ℝ) (injective : Function.Injective velocity)
    (cross : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      let q := affineCutPositions m.positions velocity t
      ChordsCross (cutGermPoint v 1 (q ∘ π) g) (cutGermPoint v 1 (q ∘ π) ((cutNormalType v 1 U).other g))
        (cutGermPoint v 1 ((q ∘ π) ∘ E) j) (cutGermPoint v 1 ((q ∘ π) ∘ E) ((cutNormalType v 1 W).other j))) :
    ∃ σ > 0, ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      let q := affineCutPositions m.positions velocity t
      ∀ leftSide rightSide : Bool,
        Nonempty (ChordCornerProbes
          (cutGermPoint v 1 (q ∘ π) g) (cutGermPoint v 1 (q ∘ π) ((cutNormalType v 1 U).other g))
          (cutGermPoint v 1 ((q ∘ π) ∘ E) j) (cutGermPoint v 1 ((q ∘ π) ∘ E) ((cutNormalType v 1 W).other j))
          leftSide rightSide
          (cutTotalLength v a m.cut q - cutTotalLength v a m.cut m.positions + σ * t)) := by
  let g' := (cutNormalType v 1 U).other g
  let j' := (cutNormalType v 1 W).other j
  let ar := cutArclength m.positions
  have sameSide : cutGermSide g = cutGermSide j := cutGermSide_eq_of_face_edge commonFace commonEdge
  have left : (cutGermSide g).side ≠ (cutGermSide g').side := cutGermSide_ne_other g
  have right : (cutGermSide g).side ≠ (cutGermSide j').side := sameSide.symm ▸ cutGermSide_ne_other j
  have near : ar (π g.vertex) = ar (π (E j.vertex)) := by
    apply (cutGermSide g).pointAtArclength_injective
    simpa only [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, ← sameSide] using meeting
  have far : (cutGermSide g').pointAtArclength (ar (π g'.vertex)) ≠
      (cutGermSide j').pointAtArclength (ar (π (E j'.vertex))) := by
    simpa only [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, g', j'] using departing
  have rates : velocity (π g.vertex) ≠ velocity (π (E j.vertex)) :=
    injective.ne (projected_cutEdge_ne_deck_image_of_shared_cell h outside g.vertex j.vertex commonEdge)
  have crosses : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      ChordsCross ((cutGermSide g).affinePoint (ar (π g.vertex)) (velocity (π g.vertex)) t)
        ((cutGermSide g').affinePoint (ar (π g'.vertex)) (velocity (π g'.vertex)) t)
        ((cutGermSide g).affinePoint (ar (π g.vertex)) (velocity (π (E j.vertex))) t)
        ((cutGermSide j').affinePoint (ar (π (E j'.vertex))) (velocity (π (E j'.vertex))) t) := by
    simpa only [cutGermPoint_affine_projectRegular, cutGermPoint_affine_deckProjectRegular,
      ← sameSide, ← near, ar, g', j'] using cross
  obtain ⟨σ, positive, savings⟩ := eventually_arclength_contact_probes left right rates far crosses
    (m.hasDerivAt_affine_length_zero velocity)
  refine ⟨σ, positive, ?_⟩
  simpa only [cutGermPoint_affine_projectRegular, cutGermPoint_affine_deckProjectRegular,
    ← sameSide, ← near, affineCutPositions_zero, ar, g', j'] using savings


set_option maxHeartbeats 1600000 in
/-- One affine perturbation of a departing contact gives distinct
periodic coordinates, a transverse intersection, and the short pieces
needed for the comparison with the unperturbed period. -/
theorem ShortestCut.exists_affine_deck_contact_corner_probes
    (m : ShortestCut v a S) (outside : ∀ k : ℤ, a ^ k ≠ h)
    (g : CutGerm v 1 U) (j : CutGerm v 1 W)
    (commonFace : g.face = j.face)
    (commonEdge : cutEdgeCell v 1 U g.vertex = cutEdgeCell v 1 W j.vertex)
    (meeting : cutGermPoint v 1 (m.positions ∘ π) g = cutGermPoint v 1 ((m.positions ∘ π) ∘ E) j)
    (departing : cutGermPoint v 1 (m.positions ∘ π) ((cutNormalType v 1 U).other g) ≠
      cutGermPoint v 1 ((m.positions ∘ π) ∘ E) ((cutNormalType v 1 W).other j)) :
    ∃ (velocity : CutEdge v a S → ℝ) (σ : ℝ), Function.Injective velocity ∧ 0 < σ ∧
      ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
        let q := affineCutPositions m.positions velocity t
        let x := cutGermPoint v 1 (q ∘ π) g
        let x' := cutGermPoint v 1 (q ∘ π) ((cutNormalType v 1 U).other g)
        let y := cutGermPoint v 1 ((q ∘ π) ∘ E) j
        let y' := cutGermPoint v 1 ((q ∘ π) ∘ E) ((cutNormalType v 1 W).other j)
        Function.Injective (fun e => cutCoordinate v a e (q e)) ∧ ChordsCross x x' y y' ∧
          ∀ leftSide rightSide : Bool, Nonempty (ChordCornerProbes x x' y y' leftSide rightSide
            (cutTotalLength v a m.cut q - cutTotalLength v a m.cut m.positions + σ * t)) := by
  obtain ⟨velocity, margin, injective, positive, improves⟩ :=
    m.exists_affine_perturbation_with_deck_contact_saving h outside g j commonFace commonEdge meeting departing
  have crosses : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      let q := affineCutPositions m.positions velocity t
      ChordsCross (cutGermPoint v 1 (q ∘ π) g) (cutGermPoint v 1 (q ∘ π) ((cutNormalType v 1 U).other g))
        (cutGermPoint v 1 ((q ∘ π) ∘ E) j) (cutGermPoint v 1 ((q ∘ π) ∘ E) ((cutNormalType v 1 W).other j)) := by
    filter_upwards [improves, self_mem_nhdsWithin] with t better tPos
    let q := affineCutPositions m.positions velocity t
    have cost : 0 ≤ cutTotalLength v a m.cut q - cutTotalLength v a m.cut m.positions :=
      sub_nonneg.mpr (m.shortest S m.cut q rfl)
    have strict := add_pos_of_nonneg_of_pos cost (mul_pos positive tPos)
    exact cutGermChordsCross_of_exchange_shorter (q ∘ π) ((q ∘ π) ∘ E) g j commonFace commonEdge
      (sub_pos.mp (strict.trans better.2))
  obtain ⟨σ, σPos, probes⟩ := m.eventually_deck_contact_corner_probes h outside g j commonFace commonEdge
    meeting departing velocity injective crosses
  refine ⟨velocity, σ, injective, σPos, ?_⟩
  filter_upwards [improves, crosses, probes] with t distinct transverse saving
  exact ⟨distinct.1, transverse, saving⟩


/-- The two affine parameters of the crossing approach zero as the
two periodic chords return to their original common mark. -/
theorem ShortestCut.deck_contact_parameters_at_zero (m : ShortestCut v a S)
    (g : CutGerm v 1 U) (j : CutGerm v 1 W)
    (commonFace : g.face = j.face)
    (commonEdge : cutEdgeCell v 1 U g.vertex = cutEdgeCell v 1 W j.vertex)
    (meeting : cutGermPoint v 1 (m.positions ∘ π) g = cutGermPoint v 1 ((m.positions ∘ π) ∘ E) j)
    (departing : cutGermPoint v 1 (m.positions ∘ π) ((cutNormalType v 1 U).other g) ≠
      cutGermPoint v 1 ((m.positions ∘ π) ∘ E) ((cutNormalType v 1 W).other j))
    (velocity : CutEdge v a S → ℝ) :
    let q := fun t => affineCutPositions m.positions velocity t ∘ π
    let x := fun t => coordinates (cutGermPoint v 1 (q t) g)
    let x' := fun t => coordinates (cutGermPoint v 1 (q t) ((cutNormalType v 1 U).other g))
    let y := fun t => coordinates (cutGermPoint v 1 (q t ∘ E) j)
    let y' := fun t => coordinates (cutGermPoint v 1 (q t ∘ E) ((cutNormalType v 1 W).other j))
    let r := fun t => lineIntersectionParameter (x t) (x' t) (y t) (y' t)
    let s := fun t => lineIntersectionParameter (y t) (y' t) (x t) (x' t)
    ContinuousAt r 0 ∧ r 0 = 0 ∧ ContinuousAt s 0 ∧ s 0 = 0 := by
  let g' := (cutNormalType v 1 U).other g
  let j' := (cutNormalType v 1 W).other j
  let ar := cutArclength m.positions
  have sameSide : cutGermSide g = cutGermSide j := cutGermSide_eq_of_face_edge commonFace commonEdge
  have left : (cutGermSide g).side ≠ (cutGermSide g').side := cutGermSide_ne_other g
  have right : (cutGermSide g).side ≠ (cutGermSide j').side := sameSide.symm ▸ cutGermSide_ne_other j
  have near : ar (π g.vertex) = ar (π (E j.vertex)) := by
    apply (cutGermSide g).pointAtArclength_injective
    simpa only [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, ← sameSide] using meeting
  have far : (cutGermSide g').pointAtArclength (ar (π g'.vertex)) ≠
      (cutGermSide j').pointAtArclength (ar (π (E j'.vertex))) := by
    simpa only [cutGermPoint_projectRegular, cutGermPoint_deckProjectRegular, g', j'] using departing
  simpa only [cutGermPoint_affine_projectRegular, cutGermPoint_affine_deckProjectRegular,
    ← sameSide, ← near, ar, g', j'] using
    (arclength_contact_parameters_at_zero (r := ar (π g.vertex)) (va := velocity (π g.vertex))
      (vb := velocity (π g'.vertex)) (vc := velocity (π (E j.vertex))) (vd := velocity (π (E j'.vertex)))
      left right far)

section DepartingEndpoint

variable {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (p : CutEdge v 1 A → EdgePosition) (q : CutEdge v 1 B → EdgePosition)

local notation "P" => projectivePositions (fun e => cutCoordinate v 1 e (p e))
local notation "Q" => projectivePositions (fun e => cutCoordinate v 1 e (q e))
local notation "TA" => cutNormalType v 1 A
local notation "TB" => cutNormalType v 1 B
local notation "X" => cutGeodesicTrace v 1 p
local notation "Y" => cutGeodesicTrace v 1 q

private theorem coordinates_cutGermPoint {T : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (r : CutEdge v 1 T → EdgePosition) (g : CutGerm v 1 T) :
    coordinates (cutGermPoint v 1 r g) = faceCoordinates g.face.base
      ((cutNormalType v 1 T).realizeVertex (projectivePositions (fun e => cutCoordinate v 1 e (r e))) g.vertex).1.val := by
  change coordinates (idealPoint (cutNormalType v 1 T) (fun e => cutCoordinate v 1 e (r e)) g) = _
  simpa only [cutGermIdealArc, chordPoint_zero, cutGermArc, Path.source] using
    coordinates_cutGermIdealArc r g 0

private theorem cutGermPoint_eq_iff_realizeVertex_eq (g : CutGerm v 1 A) (j : CutGerm v 1 B)
    (face : g.face = j.face) :
    cutGermPoint v 1 p g = cutGermPoint v 1 q j ↔
      (TA).realizeVertex P g.vertex = (TB).realizeVertex Q j.vertex := by
  rw [← coordinates_injective.eq_iff, coordinates_cutGermPoint, coordinates_cutGermPoint, ← face]
  let f := g.face
  refine ⟨fun equal => ?_, fun equal => congrArg (fun z : CosetCover v 1 => faceCoordinates f.base z.1.val) equal⟩
  obtain ⟨x, hx⟩ := (TA).realizeArc_mem_realization P g rfl 0
  obtain ⟨y, hy⟩ := (TB).realizeArc_mem_realization Q j face.symm 0
  rw [Path.source] at hx hy
  rw [← hx, ← hy] at equal ⊢
  have points : x = y := Subtype.ext (faceCoordinates_injOn f.base x.property y.property equal)
  rw [points]

private theorem cutEdgeCell_eq_of_realizedVertex_eq {e : CutEdge v 1 A} {d : CutEdge v 1 B}
    (same : (TA).realizeVertex P e = (TB).realizeVertex Q d) :
    cutEdgeCell v 1 A e = cutEdgeCell v 1 B d := by
  have base : (cutEdgeCell v 1 A e).base = (cutEdgeCell v 1 B d).base := by
    apply Subtype.ext
    ext i
    change i ∈ ((TA).edge e).base.val ↔ i ∈ ((TB).edge d).base.val
    rw [← (TA).realizeVertex_support P e i, ← (TB).realizeVertex_support Q d i, same]
  have left := (cutEdgeEnds v 1 A e).1
  have right : (cutEdgeCell v 1 B d).HasVertex e.val.1 :=
    hasVertex_of_active_in_chart v 1 (by decide) (same ▸ realizedVertex_active v 1 p left)
  exact eq_of_base_and_sheet base left.member right.member (left.sheet.trans right.sheet.symm)

/-- A proper intersection with no transverse crossing supplies two
germs in a common face with the same near and distinct far endpoints. -/
theorem exists_cutGerms_with_distinct_partners_of_nontransverse_intersection
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (connected : IsPreconnected Y)
    (meet : (X ∩ Y).Nonempty) (proper : ¬ Y ⊆ X)
    (noTransverse : ∀ f : CoverCell v 1 3, ¬ cutFaceChordsCross v 1 p q f) :
    ∃ (g : CutGerm v 1 A) (j : CutGerm v 1 B), g.face = j.face ∧
      cutEdgeCell v 1 A g.vertex = cutEdgeCell v 1 B j.vertex ∧
      cutGermPoint v 1 p g = cutGermPoint v 1 q j ∧
      cutGermPoint v 1 p ((TA).other g) ≠ cutGermPoint v 1 q ((TB).other j) := by
  obtain ⟨e, d, same, j, vertex, departs⟩ :=
    exists_shared_endpoint_with_departing_arc_of_no_transverse_crossing v 1 p q dim connected
      meet proper noTransverse
  subst d
  have cell := cutEdgeCell_eq_of_realizedVertex_eq p q same
  have inc : (cutEdgeCell v 1 A e).Incidence j.face := cell.symm ▸ j.property
  let g : CutGerm v 1 A := ⟨(e, j.face), inc⟩
  refine ⟨g, j, rfl, cell, (cutGermPoint_eq_iff_realizeVertex_eq p q g j rfl).mpr same, ?_⟩
  intro equal
  have partnerFace : ((TA).other g).face = ((TB).other j).face :=
    ((TA).other_face g).trans ((TB).other_face j).symm
  have partner := (cutGermPoint_eq_iff_realizeVertex_eq p q ((TA).other g) ((TB).other j) partnerFace).mp equal
  let arc := (TB).realizeArc Q j
  have startIn : arc 0 ∈ X := by
    rw [arc.source, ← same]
    exact realizeVertex_mem_cutGeodesicTrace v 1 p e
  have endIn : arc 1 ∈ X := by
    rw [arc.target, ← partner]
    exact realizeVertex_mem_cutGeodesicTrace v 1 p ((TA).other g).vertex
  have distinct : arc 0 ≠ arc 1 := fun eq =>
    zero_ne_one ((TB).realizeArc_injective Q j eq)
  have contained := trace_subset_on_face_of_two_common_points v 1 p q j.face
    ⟨⟨startIn, realizeArc_mem_cutGeodesicTrace v 1 q j 0⟩, (TB).realizeArc_mem_realization Q j rfl 0⟩
    ⟨⟨endIn, realizeArc_mem_cutGeodesicTrace v 1 q j 1⟩, (TB).realizeArc_mem_realization Q j rfl 1⟩ distinct
  apply departs
  rintro _ ⟨t, rfl⟩
  exact contained ⟨realizeArc_mem_cutGeodesicTrace v 1 q j t, (TB).realizeArc_mem_realization Q j rfl t⟩

end DepartingEndpoint


end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.exists_affine_perturbation_with_deck_contact_saving
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_cutGerms_with_distinct_partners_of_nontransverse_intersection
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGermChordsCross_of_exchange_shorter

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.eventually_deck_contact_corner_probes

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.exists_affine_deck_contact_corner_probes

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.deck_contact_parameters_at_zero
