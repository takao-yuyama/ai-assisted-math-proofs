import WellNestedWordProblem.AnnulusSplitting.FragmentFaceLength
import WellNestedWordProblem.AnnulusSplitting.ConjugateCutPositions

/-! Transverse geodesic chords give a noncollinear corner where the
corresponding clipped pieces meet. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective SimpleGraph

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusClippedCorner {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}
variable {A : PositionedRegularCut v a} {i : Bool} {f : CoverCell v 1 3} {active : Finset ℤ}

private theorem determinant_subarc_corner_ne_zero (a a' b b' : Coordinates) {s t u w : ℝ}
    (join : blend t a a' = blend u b b')
    (left : t ≠ s) (right : w ≠ u) (transverse : determinant a a' b' ≠ 0) :
    determinant (blend s a a') (blend t a a') (blend w b b') ≠ 0 := by
  have atJoint : determinant a a' (blend u b b') = 0 := by
    rw [← join]
    simp [determinant, blend]
    ring
  have along (r : ℝ) :
      determinant a a' (blend r b b') = (1 - r) * determinant a a' b + r * determinant a a' b' := by
    simp [determinant, blend]
    ring
  have relation : (1 - u) * determinant a a' (blend w b b') = (w - u) * determinant a a' b' := by
    rw [along w]
    rw [along u] at atJoint
    linear_combination (1 - w) * atJoint
  have factor : determinant (blend s a a') (blend t a a') (blend w b b') =
      (t - s) * determinant a a' (blend w b b') := by
    simp [determinant, blend]
    ring
  refine factor ▸ mul_ne_zero (sub_ne_zero.mpr left) ?_
  intro zero
  rw [zero, mul_zero] at relation
  exact mul_ne_zero (sub_ne_zero.mpr right) transverse relation.symm


/-- Hyperbolic points on two transverse chords give a strict angle
at the common parameter if neither point is the joint. -/
theorem noncollinearAt_of_transverse_subarc (left joint right : UpperHalfPlane) (a a' b b' : Coordinates)
    {s t u w : ℝ} (onLeft : coordinates left = blend s a a')
    (atJointLeft : coordinates joint = blend t a a')
    (atJointRight : coordinates joint = blend u b b')
    (onRight : coordinates right = blend w b b')
    (leftDiff : t ≠ s) (rightDiff : w ≠ u) (transverse : determinant a a' b' ≠ 0) :
    NoncollinearAt left joint right := by
  rw [noncollinearAt_iff, onLeft, atJointLeft, onRight]
  exact determinant_subarc_corner_ne_zero a a' b b' (atJointLeft.symm.trans atJointRight)
    leftDiff rightDiff transverse

set_option maxHeartbeats 1900000 in
/-- Taking genuine subsegments of two transverse chords preserves
the noncollinearity at their shared endpoint. -/
theorem noncollinearAt_clippedOrbitFaceJoint
    (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f) {j k : active} {r s : Bool}
    (cross : cutFaceChordsCross v 1 (A.orbitCutPositions g j.val) (A.orbitCutPositions g k.val) f)
    (joint : clippedOrbitFaceEndpoint arcs j r = clippedOrbitFaceEndpoint arcs k s) :
    NoncollinearAt (clippedOrbitFaceIdealPoint arcs (clippedOrbitFaceEndpoint arcs j (!r)))
      (clippedOrbitFaceIdealPoint arcs (clippedOrbitFaceEndpoint arcs j r))
      (clippedOrbitFaceIdealPoint arcs (clippedOrbitFaceEndpoint arcs k (!s))) := by
  let p := A.orbitCutPositions g j.val
  let q := A.orbitCutPositions g k.val
  obtain ⟨h, hFace, hArc⟩ := (arcs j).exists_cutGerm
  obtain ⟨l, lFace, lArc⟩ := (arcs k).exists_cutGerm
  let x := coordinates (cutGermPoint v 1 p h)
  let x' := coordinates (cutGermPoint v 1 p ((cutNormalType v 1 _).other h))
  let y := coordinates (cutGermPoint v 1 q l)
  let y' := coordinates (cutGermPoint v 1 q ((cutNormalType v 1 _).other l))
  have crosses := cutFaceChordsCross_at v 1 cross h l hFace lFace
  obtain ⟨_, _, _, _, _, determinantNe⟩ := crosses.exists_transverse_meeting
  let param (d : active) (b : Bool) := if b then (arcs d).hi else (arcs d).lo
  let pos (d : active) (b : Bool) :=
    coordinates (clippedOrbitFaceIdealPoint arcs (clippedOrbitFaceEndpoint arcs d b))
  have revNe (d : active) (b : Bool) : (param d (!b) : ℝ) ≠ (param d b : ℝ) := by
    intro eq
    have same : param d (!b) = param d b := Subtype.ext eq
    cases b
    · exact (arcs d).ordered.ne same.symm
    · exact (arcs d).ordered.ne same
  have left (b : Bool) : pos j b = blend (param j b : ℝ) x x' := by
    change coordinates (clippedOrbitFaceIdealPoint arcs (clippedOrbitFaceEndpoint arcs j b)) = _
    rw [coordinates_clippedOrbitFaceIdealPoint]
    change faceCoordinates f.base ((arcs j).point (param j b)).1.val = _
    rw [hArc, ← hFace]
    exact realizeArc_projective_coordinates (fun e => cutCoordinate v 1 e (p e)) h (param j b)
  have right (b : Bool) : pos k b = blend (param k b : ℝ) y y' := by
    change coordinates (clippedOrbitFaceIdealPoint arcs (clippedOrbitFaceEndpoint arcs k b)) = _
    rw [coordinates_clippedOrbitFaceIdealPoint]
    change faceCoordinates f.base ((arcs k).point (param k b)).1.val = _
    rw [lArc, ← lFace]
    exact realizeArc_projective_coordinates (fun e => cutCoordinate v 1 e (q e)) l (param k b)
  have equal : pos j r = pos k s := congrArg (coordinates ∘ clippedOrbitFaceIdealPoint arcs) joint
  rw [left r, right s] at equal
  apply (noncollinearAt_iff _ _ _).mpr
  change determinant (pos j (!r)) (pos j r) (pos k (!s)) ≠ 0
  rw [left, left, right]
  exact determinant_subarc_corner_ne_zero x x' y y' equal (revNe j r).symm (revNe k s) determinantNe

/-- The ideal-triangle chart of an endpoint of the clipped arc. -/
abbrev ClippedOrbitFaceArc.idealEndpoint {n : ℤ} (B : ClippedOrbitFaceArc A g i n f)
    (finish : Bool) :=
  let t := if finish then B.hi else B.lo
  faceIdealPoint f.base (B.point t).1.val (B.point_inTriangle t)

/-- The saving at a joint is bounded by the lengths of both pieces and
the gain from replacing the two sides of the corner by a single chord. -/
def ClippedOrbitFaceArc.cornerSaving {n m : ℤ}
    (left : ClippedOrbitFaceArc A g i n f) (right : ClippedOrbitFaceArc A g i m f) (r s : Bool) : ℝ :=
  let x := left.idealEndpoint (!r)
  let y := left.idealEndpoint r
  let z := right.idealEndpoint (!s)
  min left.hyperbolicLength (min right.hyperbolicLength (dist x y + dist y z - dist x z))

/-- A transverse joint saves at least the smaller of the two clipped
lengths and the triangle defect. This bound is uniform over simple
paths through the segment graph of the face. -/
theorem dist_add_corner_saving_le_sum_clippedOrbitFaceLengths
    (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f) {j k : active} {r s : Bool}
    (cross : cutFaceChordsCross v 1 (A.orbitCutPositions g j.val) (A.orbitCutPositions g k.val) f)
    (joint : clippedOrbitFaceEndpoint arcs j r = clippedOrbitFaceEndpoint arcs k s)
    {u w : ClippedOrbitFaceVertex arcs} (path : (clippedOrbitFaceGraph arcs).Walk u w) (simple : path.IsPath) :
    0 < (arcs j).cornerSaving (arcs k) r s ∧
      dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) +
        (arcs j).cornerSaving (arcs k) r s ≤ ∑ t : active, (arcs t).hyperbolicLength := by
  let pos := clippedOrbitFaceIdealPoint arcs
  let x := clippedOrbitFaceEndpoint arcs j (!r)
  let y := clippedOrbitFaceEndpoint arcs j r
  let z := clippedOrbitFaceEndpoint arcs k (!s)
  let defect := dist (pos x) (pos y) + dist (pos y) (pos z) - dist (pos x) (pos z)
  let saving := min (arcs j).hyperbolicLength (min (arcs k).hyperbolicLength defect)
  have angle : NoncollinearAt (pos x) (pos y) (pos z) :=
    noncollinearAt_clippedOrbitFaceJoint arcs cross joint
  have defectPositive : 0 < defect := sub_pos.mpr (dist_lt_dist_add_of_noncollinear _ _ _ angle)
  have savingPositive : 0 < saving :=
    lt_min (arcs j).hyperbolicLength_pos (lt_min (arcs k).hyperbolicLength_pos defectPositive)
  refine ⟨savingPositive, ?_⟩
  have missing {l : active}
      (off : Sym2.mk (clippedOrbitFaceEndpoint arcs l false) (clippedOrbitFaceEndpoint arcs l true) ∉ path.edges)
      (atMost : saving ≤ (arcs l).hyperbolicLength) :
      dist (pos u) (pos w) + saving ≤ ∑ t : active, (arcs t).hyperbolicLength :=
    (add_le_add (le_refl (dist (pos u) (pos w))) atMost).trans
      (dist_add_omitted_length_le_sum_faceSegments (clippedOrbitFaceEndpoint arcs · false)
        (clippedOrbitFaceEndpoint arcs · true) _ pos path simple.isTrail off)
  by_cases first : Sym2.mk (clippedOrbitFaceEndpoint arcs j false) (clippedOrbitFaceEndpoint arcs j true) ∈ path.edges
  · by_cases second : Sym2.mk (clippedOrbitFaceEndpoint arcs k false) (clippedOrbitFaceEndpoint arcs k true) ∈ path.edges
    · have left : Sym2.mk x y ∈ path.edges := by
        cases r
        · exact (Sym2.eq_swap ▸ first)
        · exact first
      have right : Sym2.mk y z ∈ path.edges := by
        change Sym2.mk (clippedOrbitFaceEndpoint arcs j r) (clippedOrbitFaceEndpoint arcs k (!s)) ∈ path.edges
        rw [joint]
        cases s
        · exact second
        · exact (Sym2.eq_swap ▸ second)
      have different : x ≠ z := by
        intro same
        have ne := (noncollinearAt_iff _ _ _).mp angle
        change determinant (coordinates (pos x)) (coordinates (pos y)) (coordinates (pos z)) ≠ 0 at ne
        rw [same] at ne
        exact ne (by unfold determinant; ring)
      have atMost : saving ≤ defect := (min_le_right _ _).trans (min_le_right _ _)
      exact (add_le_add (le_refl (dist (pos u) (pos w))) atMost).trans
        ((dist_add_triangle_defect_le_sum_walk_darts_of_corner_edges pos path simple different left right).trans
          (sum_walk_darts_le_sum_clippedOrbitFaceLengths arcs path simple.isTrail))
    · exact missing second ((min_le_right _ _).trans (min_le_left _ _))
  · exact missing first (min_le_left _ _)

/-- The endpoints of any simple path in a face with a transverse
joint are strictly closer than the total length of the face pieces. -/
theorem dist_lt_sum_clippedOrbitFaceLengths_of_transverse_joint
    (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f) {j k : active} {r s : Bool}
    (cross : cutFaceChordsCross v 1 (A.orbitCutPositions g j.val) (A.orbitCutPositions g k.val) f)
    (joint : clippedOrbitFaceEndpoint arcs j r = clippedOrbitFaceEndpoint arcs k s)
    {u w : ClippedOrbitFaceVertex arcs} (path : (clippedOrbitFaceGraph arcs).Walk u w) (simple : path.IsPath) :
    dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) <
      ∑ t : active, (arcs t).hyperbolicLength := by
  obtain ⟨positive, bound⟩ := dist_add_corner_saving_le_sum_clippedOrbitFaceLengths arcs cross joint path simple
  exact (lt_add_of_pos_right _ positive).trans_le bound

/-- A transverse joint within a lifted face, expressed without choosing
the finite family of pieces or their orientations. -/
def HasTransverseClippedCorner (A : PositionedRegularCut v a) (g : G) (i : Bool)
    (f : CoverCell v 1 3) : Prop :=
  ∃ n m : ℤ, n ≠ m ∧ cutFaceChordsCross v 1 (A.orbitCutPositions g n) (A.orbitCutPositions g m) f ∧
    ((clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ clippedShoreBoundary (A.geometricSideOrbit g i) m) ∩
      range (f.realization (by decide))).Nonempty

set_option maxHeartbeats 4000000 in
/-- Retain the two clipped arcs and their actual joint when using the
quantitative path comparison. -/
theorem exists_corner_saving_for_clippedOrbitFacePath
    (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f)
    (complete : ∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
      range (f.realization (by decide))).Nonempty → n ∈ active)
    {n m : ℤ} (different : n ≠ m)
    (cross : cutFaceChordsCross v 1 (A.orbitCutPositions g n) (A.orbitCutPositions g m) f)
    {z : CosetCover v (1 : G)}
    (onLeft : z ∈ clippedShoreBoundary (A.geometricSideOrbit g i) n)
    (onRight : z ∈ clippedShoreBoundary (A.geometricSideOrbit g i) m)
    (onFace : z ∈ range (f.realization (by decide)))
    {u w : ClippedOrbitFaceVertex arcs} (path : (clippedOrbitFaceGraph arcs).Walk u w) (simple : path.IsPath) :
    ∃ (left : ClippedOrbitFaceArc A g i n f) (right : ClippedOrbitFaceArc A g i m f) (r s : Bool),
      left.endpoint r = z ∧ right.endpoint s = z ∧ 0 < left.cornerSaving right r s ∧
      dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) + left.cornerSaving right r s ≤
        ∑ t : active, (arcs t).hyperbolicLength := by
  let j : active := ⟨n, complete n ⟨z, onLeft, onFace⟩⟩
  let k : active := ⟨m, complete m ⟨z, onRight, onFace⟩⟩
  obtain ⟨r, first⟩ := (arcs j).exists_endpoint_of_shared_point (j := m) different.symm ⟨onLeft, onFace⟩ onRight
  obtain ⟨s, second⟩ := (arcs k).exists_endpoint_of_shared_point (j := n) different ⟨onRight, onFace⟩ onLeft
  have joint : clippedOrbitFaceEndpoint arcs j r = clippedOrbitFaceEndpoint arcs k s :=
    Subtype.ext (first.trans second.symm)
  have crossAt : cutFaceChordsCross v 1 (A.orbitCutPositions g j.val) (A.orbitCutPositions g k.val) f := cross
  obtain ⟨positive, bound⟩ :=
    dist_add_corner_saving_le_sum_clippedOrbitFaceLengths arcs (j := j) (k := k) (r := r) (s := s)
      (u := u) (w := w) crossAt joint path simple
  exact ⟨arcs j, arcs k, r, s, first, second, positive, bound⟩

set_option maxHeartbeats 4000000 in
theorem dist_lt_sum_clippedOrbitFaceLengths_of_transverse_corner
    (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f)
    (complete : ∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
      range (f.realization (by decide))).Nonempty → n ∈ active)
    (corner : HasTransverseClippedCorner A g i f)
    {u w : ClippedOrbitFaceVertex arcs} (path : (clippedOrbitFaceGraph arcs).Walk u w) (simple : path.IsPath) :
    dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) <
      ∑ t : active, (arcs t).hyperbolicLength := by
  obtain ⟨n, m, different, cross, z, both, onFace⟩ := corner
  obtain ⟨_, _, _, _, _, _, positive, bound⟩ :=
    exists_corner_saving_for_clippedOrbitFacePath arcs complete (n := n) (m := m) (z := z) (u := u) (w := w)
      different cross both.1 both.2 onFace path simple
  exact (lt_add_of_pos_right _ positive).trans_le bound

set_option maxHeartbeats 1500000 in
/-- The crossing between consecutive axes gives a surviving transverse
corner of the alternating clipped boundary. -/
theorem LocallyShortestAxis.exists_transverseClippedCorner_of_crossing
    (A : LocallyShortestAxis v a) (g : G) (i : Bool)
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (last : ∀ x : CosetCover v (1 : G), ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (crossing : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty) :
    ∃ f : CoverCell v 1 3, HasTransverseClippedCorner A.positioned g i f := by
  obtain ⟨z, hits⟩ := crossing
  have first : cutGeodesicTrace v 1 (A.orbitCutPositions g 0) = A.trace := by
    rw [← A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim 0,
      A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim]
  have second : cutGeodesicTrace v 1 (A.orbitCutPositions g 1) =
      v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace := by
    rw [A.cutGeodesicTrace_orbitCutPositions, zpow_one]
  have hit : z ∈ cutGeodesicTrace v 1 (A.orbitCutPositions g 0) ∩
      cutGeodesicTrace v 1 (A.orbitCutPositions g 1) := by
    rwa [first, second]
  rcases cutGeodesicTrace_transverse_or_shared_endpoint v 1 (A.orbitCutPositions g 0) (A.orbitCutPositions g 1)
    hit with ⟨f, transverse, active⟩ | ⟨e, f, cell, coord⟩
  · have pieces := (A.local_corner_of_geometric_alternation i dim square last hits).1
    have inFace := mem_face_of_all_vertices_active v 1 dim active
    exact ⟨f, 0, 1, by decide, transverse, z, pieces, inFace⟩
  · have eq := cutEdgePoint_eq_of_cell_eq_and_coordinate_eq
      (A.orbitCutPositions g 0) (A.orbitCutPositions g 1) cell coord
    have avoid := A.orbitCutPoint_avoid_adjacent_traces positions distinct outside 0 e
    have onSecond : cutEdgePoint (A.orbitCutPositions g 0) e ∈ cutGeodesicTrace v 1 (A.orbitCutPositions g 1) :=
      eq.symm ▸ cutEdgePoint_mem_trace (A.orbitCutPositions g 1) f
    exact (avoid (Or.inr onSecond)).elim

section PreviousCorner

variable (A : PositionedRegularCut v a)

private theorem identityDeckSheet_at_one : identityDeckSheet (1 : G) = Equiv.refl _ := by
  ext x
  induction x using Quotient.inductionOn with
  | _ x =>
    change Geometry.Schreier.vertex 1 (1 * x) = Geometry.Schreier.vertex 1 x
    rw [one_mul]

omit [Fintype V] in
private theorem cutFaceChordsCross_sheetPullback_left_of_refl
    {U W : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (σ : Equiv.Perm (Geometry.Schreier.Vertex (1 : G)))
    (action : ∀ k : G, ∀ x, σ (Geometry.Schreier.rightTranslate 1 k x) = Geometry.Schreier.rightTranslate 1 k (σ x))
    (identity : σ = Equiv.refl _) (p : CutEdge v 1 U → EdgePosition) (q : CutEdge v 1 W → EdgePosition)
    (f : CoverCell v 1 3) (cross : cutFaceChordsCross v 1 p q f) :
    cutFaceChordsCross v 1 (p ∘ sheetCutEdgeEquiv v 1 σ action) q f := by
  subst σ
  let E : CutEdge v 1 U ≃ CutEdge v 1 U := sheetCutEdgeEquiv v 1 (Equiv.refl _) action
  have fixed : p ∘ E = p := funext fun e => congrArg p (Subtype.ext rfl : E e = e)
  change cutFaceChordsCross v 1 (p ∘ E) q f
  rwa [fixed]

set_option maxHeartbeats 1400000 in
/-- A transverse crossing with the immediately preceding positioned
translate gives the joint used by the quantitative face comparison. -/
theorem PositionedRegularCut.previous_cross_gives_face_joint
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a) (g : G) (i : Bool)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (f : CoverCell v 1 3)
    (cross : cutFaceChordsCross v 1 A.positions
      (A.positions ∘ sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)) f) :
    cutFaceChordsCross v 1 (A.orbitCutPositions g 0) (A.orbitCutPositions g (-1)) f ∧
    ∃ z, z ∈ clippedShoreBoundary (A.geometricSideOrbit g i) 0 ∧
      z ∈ clippedShoreBoundary (A.geometricSideOrbit g i) (-1) ∧ z ∈ range (f.realization (by decide)) := by
  refine ⟨?_, ?_⟩
  · let U := regularCutSide v a A.shore
    let E (x : G) : CutEdge v 1 (translateVertex x ⁻¹' U) ≃ CutEdge v 1 U :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet x) (identityDeckSheet_action x)
    let compare (x y : G) := cutFaceChordsCross v 1 (A.positions ∘ E x) (A.positions ∘ E y) f
    change compare (g ^ (0 : ℤ))⁻¹ (g ^ (-1 : ℤ))⁻¹
    rw [show (g ^ (0 : ℤ))⁻¹ = 1 by rw [zpow_zero, inv_one],
      show (g ^ (-1 : ℤ))⁻¹ = g by rw [zpow_neg_one, inv_inv]]
    exact cutFaceChordsCross_sheetPullback_left_of_refl (identityDeckSheet 1) (identityDeckSheet_action 1)
      identityDeckSheet_at_one _ _ f cross
  · have aligned : A.geometricSideOrbit g i = fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ i := by
      funext n
      change v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' cutGeodesicSide v 1 A.positions i = _
      rw [positions]
    have basedCross := cross
    rw [positions] at basedCross
    rw [aligned] at nested ⊢
    obtain ⟨z, clipped, face, _⟩ :=
      periodicCutSide_previous_cross_has_clipped_corner dim p g i nested (f := f) basedCross
    exact ⟨z, clipped.2, clipped.1, face⟩

end PreviousCorner

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.dist_add_corner_saving_le_sum_clippedOrbitFaceLengths

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PositionedRegularCut.previous_cross_gives_face_joint
