import WellNestedWordProblem.AnnulusSplitting.FragmentLengthSum
import WellNestedWordProblem.AnnulusSplitting.ClippedCorner

/-! At equality of weights, the one-sided replacement spends at most
the length of the initial fragment. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusOneSidedFragmentLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a g : G}
variable {A : LocallyShortestAxis v a} {i : Bool}

local notation "down" => LiftedCell.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
local notation "Γ(" Q ")" => Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) (NormalType.edge (OneSidedPatternOnFragment.pattern Q))
local notation "Cover" => CosetCover v (1 : G)

variable {B : PositionedRegularCut v a}

local notation "Γₚ(" Q ")" =>
  Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) (NormalType.edge (PositionedOneSidedPatternOnFragment.pattern Q))

theorem PositionedOneSidedPatternOnFragment.finite_germs {S : Set (V × Geometry.Schreier.Vertex a)}
    {r : RegularCutEdge v a S → EdgePosition} {F : Set Cover} (Q : PositionedOneSidedPatternOnFragment r g F) :
    Finite Γₚ(Q) :=
  (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex g)).finite_germs Q.pattern

/-- Hyperbolic length of a positioned one-sided replacement. -/
def PositionedOneSidedPatternOnFragment.hyperbolicLength {S : Set (V × Geometry.Schreier.Vertex a)}
    {r : RegularCutEdge v a S → EdgePosition} {F : Set Cover} (Q : PositionedOneSidedPatternOnFragment r g F)
    (q : Fin Q.weight → EdgePosition) : ℝ :=
  let _ := Q.finite_germs
  Q.pattern.totalLength (liftedHyperbolicCost v g) q

set_option maxHeartbeats 2600000 in
/-- An embedded one-sided pattern has just one unoriented arc per
face it meets, so a choice of one germ per such face computes length. -/
theorem PositionedOneSidedPatternOnFragment.hyperbolicLength_eq_sum {S : Set (V × Geometry.Schreier.Vertex a)}
    {r : RegularCutEdge v a S → EdgePosition} {F : Set Cover}
    (Q : PositionedOneSidedPatternOnFragment r g F) (q : Fin Q.weight → EdgePosition)
    {I : Type*} [Fintype I] (rep : I → Γₚ(Q)) (injective : Function.Injective (Germ.face ∘ rep))
    (onto : ∀ h : Γₚ(Q), ∃ j, (rep j).face = h.face) :
    Q.hyperbolicLength q = ∑ j, Q.pattern.germLength (liftedHyperbolicCost v g) q (rep j) := by
  classical
  let _ := Q.finite_germs
  let _ := Fintype.ofFinite Γₚ(Q)
  let L := Q.pattern.germLength (liftedHyperbolicCost v g) q
  let opposite := Q.pattern.other
  choose index face using onto
  have inIndex (h : Γₚ(Q)) (j : I) : index h = j ↔ h.face = (rep j).face := by
    constructor
    · intro same
      exact (face h).symm.trans (congrArg (Germ.face ∘ rep) same)
    · intro same
      exact injective ((face h).trans same)
  change (∑ h, L h) / 2 = ∑ j, L (rep j)
  rw [← Finset.sum_fiberwise_of_maps_to (fun h _ => Finset.mem_univ (index h)) L, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have pair : Finset.univ.filter (fun h : Γₚ(Q) => index h = j) = {rep j, opposite (rep j)} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, inIndex]
    exact ⟨unique_arc_in_face_of_edge_injective Q.injective_edge,
      fun eq => eq.elim (fun hit => hit ▸ rfl) (fun hit => hit.symm ▸ Q.pattern.other_face (rep j))⟩
  have reverseLength : L (opposite (rep j)) = L (rep j) :=
    Q.pattern.germLength_other _ _ (fun f e d x y => hyperbolicCost_symm f.base e.base d.base x y) (rep j)
  rw [pair, Finset.sum_pair (Q.pattern.other_ne (rep j)).symm, reverseLength]
  ring

theorem OneSidedPatternOnFragment.finite_germs {F : Set Cover} (Q : OneSidedPatternOnFragment A g F) :
    Finite Γ(Q) :=
  Q.asPositioned.finite_germs

/-- Hyperbolic length of a positioned one-sided replacement. -/
def OneSidedPatternOnFragment.hyperbolicLength {F : Set Cover} (Q : OneSidedPatternOnFragment A g F)
    (q : Fin Q.weight → EdgePosition) : ℝ :=
  Q.asPositioned.hyperbolicLength q

/-- An embedded one-sided pattern has just one unoriented arc per
face it meets, so a choice of one germ per such face computes length. -/
theorem OneSidedPatternOnFragment.hyperbolicLength_eq_sum {F : Set Cover}
    (Q : OneSidedPatternOnFragment A g F) (q : Fin Q.weight → EdgePosition)
    {I : Type*} [Fintype I] (rep : I → Γ(Q)) (injective : Function.Injective (Germ.face ∘ rep))
    (onto : ∀ h : Γ(Q), ∃ j, (rep j).face = h.face) :
    Q.hyperbolicLength q = ∑ j, Q.pattern.germLength (liftedHyperbolicCost v g) q (rep j) :=
  Q.asPositioned.hyperbolicLength_eq_sum q rep injective onto

set_option maxHeartbeats 6500000 in
/-- A prescribed lifted face can account for its corner saving in the
total length of the replacement. The bound retains the two clipped
arcs at the specified transverse joint. -/
theorem PositionedOneSidedPatternOnFragment.exists_length_bounds_with_corner_saving
    {p : CutEdge v a B.shore → EdgePosition}
    (Q : PositionedOneSidedPatternOnFragment B.positions g (clippedShoreBoundary (B.geometricSideOrbit g i) 0))
    (weight : Q.weight = (B.fragmentCutEdges (clippedShoreBoundary (B.geometricSideOrbit g i) 0)).ncard)
    (positions : B.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (visible : ∀ f : CoverCell v 1 3,
      {n : ℤ | (clippedShoreBoundary (B.geometricSideOrbit g i) n ∩
        range (f.realization (by decide))).Nonempty}.Finite)
    (nested : ∀ n, closure (B.geometricSideOrbit g i (n + 2)) ⊆ B.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ B.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ B.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (E : Set Cover)
    (inj : Set.InjOn (v.mapTotalSheet (identityCosetToCoset a)) (clippedShoreBoundary (B.geometricSideOrbit g i) 0 \ E))
    (null : ∀ h : CutGerm v a B.shore,
      cutGermLengthMeasure p h (cutGermArc p h ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' E)) = 0)
    (preferred : Option (CoverCell v 1 3)) :
    let F := clippedShoreBoundary (B.geometricSideOrbit g i) 0
    ∃ q : Fin Q.weight → EdgePosition,
      Q.hyperbolicLength q ≤ projectedCutLength B.finiteCut p F ∧
      ∀ (d : CoverCell v 1 3), preferred = some d → ∀ (n m : ℤ) (z : Cover),
        n ≠ m → cutFaceChordsCross v 1 (B.orbitCutPositions g n) (B.orbitCutPositions g m) d →
        z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) n →
        z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) m →
        z ∈ range (d.realization (by decide)) →
        ∃ (left : ClippedOrbitFaceArc B g i n d) (right : ClippedOrbitFaceArc B g i m d) (r s : Bool),
          left.endpoint r = z ∧ right.endpoint s = z ∧ 0 < left.cornerSaving right r s ∧
          Q.hyperbolicLength q + left.cornerSaving right r s ≤ projectedCutLength B.finiteCut p F := by
  classical
  let _ := Q.finite_germs
  let _ := Fintype.ofFinite Γₚ(Q)
  let faces := (Finset.univ : Finset Γₚ(Q)).image Germ.face
  have hasRep (j : faces) : ∃ h : Γₚ(Q), h.face = j.val := by
    obtain ⟨h, _, face⟩ := Finset.mem_image.mp j.property
    exact ⟨h, face⟩
  choose rep repFace using hasRep
  obtain ⟨q, paths⟩ := Q.exists_face_path_in_lift_of_weight_eq (A := B) weight positions distinct outside dim
    visible nested last
  obtain ⟨e, _, cells, _⟩ := Q.exists_positions_projecting_cutPoints_of_weight_eq weight
  let L := Q.pattern.germLength (liftedHyperbolicCost v g) q
  have perFace (j : faces) :
      ∃ (f : CoverCell v 1 3) (active : Finset ℤ) (arcs : ∀ k : active, ClippedOrbitFaceArc B g i k.val f),
        down f = j.val ∧ L (rep j) ≤ ∑ k : active, (arcs k).hyperbolicLength ∧
        ∀ (d : CoverCell v 1 3), preferred = some d → down d = j.val → ∀ (n m : ℤ) (z : Cover),
          n ≠ m → cutFaceChordsCross v 1 (B.orbitCutPositions g n) (B.orbitCutPositions g m) d →
          z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) n →
          z ∈ clippedShoreBoundary (B.geometricSideOrbit g i) m →
          z ∈ range (d.realization (by decide)) →
          ∃ (left : ClippedOrbitFaceArc B g i n d) (right : ClippedOrbitFaceArc B g i m d) (r s : Bool),
            left.endpoint r = z ∧ right.endpoint s = z ∧ 0 < left.cornerSaving right r s ∧
            L (rep j) + left.cornerSaving right r s ≤ ∑ k : active, (arcs k).hyperbolicLength := by
    have chooseLift : ∃ f : CoverCell v 1 3, down f = j.val ∧
        ∀ (d : CoverCell v 1 3), preferred = some d → down d = j.val → f = d := by
      by_cases hasTarget : ∃ d : CoverCell v 1 3, preferred = some d ∧ down d = j.val
      · obtain ⟨f, target, projection⟩ := hasTarget
        exact ⟨f, projection, fun _ atD _ => Option.some.inj (target.symm.trans atD)⟩
      · have inc : ((cutEdgeCell v 1 (regularCutSide v a B.shore) (e (rep j).vertex).val).mapSheet
            (identityCosetToCoset g) (identityCosetToCoset_equivariant g)).Incidence (rep j).face := by
          rw [cells (rep j).vertex]
          exact (rep j).property
        obtain ⟨f, _, face⟩ := exists_face_lift_at_regular_edge
          (cutEdgeCell v 1 (regularCutSide v a B.shore) (e (rep j).vertex).val) inc
        exact ⟨f, face.trans (repFace j), fun d target projection => (hasTarget ⟨d, target, projection⟩).elim⟩
    obtain ⟨f, face, selected⟩ := chooseLift
    have downFace : down f = (rep j).face := face.trans (repFace j).symm
    obtain ⟨active, arcs, u, w, path, complete, first, second, simple⟩ := paths (rep j) f downFace
    have localLength : L (rep j) = dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) :=
      germLength_eq_dist_of_projected_clipped_endpoints arcs Q.pattern q (rep j) downFace first second
    refine ⟨f, active, arcs, face, ?_, ?_⟩
    · rw [localLength]
      exact (dist_le_sum_walk_darts (clippedOrbitFaceIdealPoint arcs) path).trans
        (sum_walk_darts_le_sum_clippedOrbitFaceLengths arcs path simple.isTrail)
    · intro d target projection n m z different cross onLeft onRight onFace
      have same := selected d target projection
      subst d
      rw [localLength]
      exact exists_corner_saving_for_clippedOrbitFacePath arcs complete (n := n) (m := m) (z := z)
        (u := u) (w := w) different cross onLeft onRight onFace path simple
  choose f active arcs projects bound saving using perFace
  have fixed : Function.Injective (down ∘ f) := by
    intro j k same
    exact Subtype.ext ((projects j).symm.trans (same.trans (projects k)))
  have sum := sum_clippedOrbitFaceLengths_le_projectedCutLength positions live f fixed active arcs E inj null
  have injective : Function.Injective (Germ.face ∘ rep) := by
    intro j k eq
    exact Subtype.ext ((repFace j).symm.trans (eq.trans (repFace k)))
  have onto (h : Γₚ(Q)) : ∃ j, (rep j).face = h.face := by
    let j : faces := ⟨h.face, Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩⟩
    exact ⟨j, repFace j⟩
  have sumEq : Q.hyperbolicLength q = ∑ j, L (rep j) :=
    Q.hyperbolicLength_eq_sum q rep injective onto
  refine ⟨q, ?_, ?_⟩
  · rw [sumEq]
    exact (Finset.sum_le_sum fun j _ => bound j).trans sum
  · intro d target n m z different cross onLeft onRight onFace
    have present : ∃ n : ℤ, (clippedShoreBoundary (B.geometricSideOrbit g i) n ∩
        range (d.realization (by decide))).Nonempty := ⟨n, z, onLeft, onFace⟩
    obtain ⟨h, face⟩ := Q.exists_germ_over_clipped_face_of_weight_eq (A := B) weight positions distinct outside dim
      visible nested last d present
    let j : faces := ⟨h.face, Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨left, right, r, s, first, second, positive, localSaving⟩ :=
      saving j d target face n m z different cross onLeft onRight onFace
    refine ⟨left, right, r, s, first, second, positive, ?_⟩
    rw [sumEq]
    let ε := left.cornerSaving right r s
    calc
      (∑ k, L (rep k)) + ε =
          (∑ k ∈ (Finset.univ : Finset faces).erase j, L (rep k)) + (L (rep j) + ε) := by
        rw [← add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      _ ≤ (∑ k ∈ (Finset.univ : Finset faces).erase j, ∑ l : active k, (arcs k l).hyperbolicLength) +
          ∑ l : active j, (arcs j l).hyperbolicLength :=
        add_le_add (Finset.sum_le_sum fun k _ => bound k) localSaving
      _ = ∑ k, ∑ l : active k, (arcs k l).hyperbolicLength :=
        Finset.sum_erase_add _ _ (Finset.mem_univ j)
      _ ≤ _ := sum

set_option maxHeartbeats 6000000 in
/-- The replacement pattern at equal weight spends at most the
length of the fragment, with a strict saving if the alternating
boundary has a transverse corner. -/
theorem OneSidedPatternOnFragment.exists_length_bounds_of_weight_eq
    {p : CutEdge v a A.shore → EdgePosition} {F : Set Cover}
    (Q : OneSidedPatternOnFragment A g F)
    (fragment : F = clippedShoreBoundary (A.geometricSideOrbit g i) 0)
    (weight : Q.weight = (A.fragmentCutEdges F).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (P : AxisPoles m a) (H : AxisPoles m g)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : CosetCover v (1 : G), ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (E : Set Cover)
    (inj : Set.InjOn (v.mapTotalSheet (identityCosetToCoset a)) (F \ E))
    (null : ∀ h : CutGerm v a A.shore,
      cutGermLengthMeasure p h (cutGermArc p h ⁻¹' (v.mapTotalSheet (identityCosetToCoset a) '' E)) = 0) :
    ∃ q : Fin Q.weight → EdgePosition,
      Q.hyperbolicLength q ≤ projectedCutLength A.finiteCut p F ∧
      ((∃ f : CoverCell v 1 3, HasTransverseClippedCorner A.positioned g i f) →
        Q.hyperbolicLength q < projectedCutLength A.finiteCut p F) := by
  subst F
  by_cases hasCorner : ∃ f : CoverCell v 1 3, HasTransverseClippedCorner A.positioned g i f
  · obtain ⟨f, n, k, different, cross, z, both, onFace⟩ := hasCorner
    obtain ⟨q, bound, saving⟩ := Q.asPositioned.exists_length_bounds_with_corner_saving
      (B := A.positioned) weight positions distinct outside dim H.live
      (A.finite_clippedShoreBoundaries_in_face P H δ hyp apart i dim) nested last E inj null (some f)
    obtain ⟨_, _, _, _, _, _, positive, shorter⟩ :=
      saving f rfl n k z different cross both.1 both.2 onFace
    exact ⟨q, bound, fun _ => (lt_add_of_pos_right _ positive).trans_le shorter⟩
  · obtain ⟨q, bound, _⟩ := Q.asPositioned.exists_length_bounds_with_corner_saving
      (B := A.positioned) weight positions distinct outside dim H.live
      (A.finite_clippedShoreBoundaries_in_face P H δ hyp apart i dim) nested last E inj null none
    exact ⟨q, bound, fun hit => (hasCorner hit).elim⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PositionedOneSidedPatternOnFragment.exists_length_bounds_with_corner_saving
