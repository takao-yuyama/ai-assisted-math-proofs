import WellNestedWordProblem.AnnulusSplitting.PositionedReversingFragment
import WellNestedWordProblem.AnnulusSplitting.ReversingAdjacentTrack
import WellNestedWordProblem.AnnulusSplitting.ComplementContact

/-! When the weight bound is an equality, each marker of the new
pattern comes from exactly one marked edge of the old fragment. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}

/-- Equality of weights identifies the markers of the pattern with the
cut points in its fragment, preserving their projected edge cells. -/
theorem PositionedOneSidedPatternOnFragment.exists_marker_equiv_of_weight_eq
    {S : Set (V × Geometry.Schreier.Vertex a)} {r : RegularCutEdge v a S → EdgePosition}
    {F : Set (CosetCover v (1 : G))}
    (P : PositionedOneSidedPatternOnFragment r g F)
    (equal : P.weight = {e | cutEdgePoint r e ∈ F}.ncard) :
    ∃ e : Fin P.weight ≃ {e : RegularCutEdge v a S | cutEdgePoint r e ∈ F}, ∀ i,
      (cutEdgeCell v 1 (regularCutSide v a S) (e i).val).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = P.pattern.edge i := by
  classical
  let I := {e : RegularCutEdge v a S | cutEdgePoint r e ∈ F}
  let project (x : RegularCutEdge v a S) :=
    (cutEdgeCell v 1 (regularCutSide v a S) x).mapSheet
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
  have lift (i : Fin P.weight) : ∃ x : I, project x.val = P.pattern.edge i := by
    obtain ⟨x, hx, eq⟩ := P.markers (mem_range_self i)
    exact ⟨⟨x, hx⟩, eq⟩
  choose f maps using lift
  have injective : Function.Injective f := by
    intro i j same
    apply P.injective_edge
    rw [← maps i, ← maps j, same]
  let _ : Finite I := (finite_cutEdges_with_point_in_compact r P.compact).to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  have card : Fintype.card (Fin P.weight) = Fintype.card I := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact equal
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, card⟩), maps⟩

/-- At equality of weights the geometric vertices of the one-sided
pattern can be placed at the projections of the actual fragment cut points. -/
theorem PositionedOneSidedPatternOnFragment.exists_positions_projecting_cutPoints_of_weight_eq
    {S : Set (V × Geometry.Schreier.Vertex a)} {r : RegularCutEdge v a S → EdgePosition}
    {F : Set (CosetCover v (1 : G))}
    (P : PositionedOneSidedPatternOnFragment r g F)
    (equal : P.weight = {e | cutEdgePoint r e ∈ F}.ncard) :
    ∃ (e : Fin P.weight ≃ {e : RegularCutEdge v a S | cutEdgePoint r e ∈ F}) (p : Fin P.weight → EdgePosition),
      (∀ i, (cutEdgeCell v 1 (regularCutSide v a S) (e i).val).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = P.pattern.edge i) ∧
      ∀ i, P.pattern.realizeVertex (projectivePositions p) i =
        v.mapTotalSheet (identityCosetToCoset g) (cutEdgePoint r (e i).val) := by
  obtain ⟨e, preserves⟩ := P.exists_marker_equiv_of_weight_eq equal
  let q (d : RegularCutEdge v a S) := cutCoordinate v 1 d (r d)
  refine ⟨e, q ∘ (fun i => (e i).val), preserves, ?_⟩
  intro i
  have placed : (cutNormalType v 1 (regularCutSide v a S)).realizeVertex
      (projectivePositions q) (e i).val = cutEdgePoint r (e i).val :=
    geodesicVertex_eq_liftedEdgePoint v r (e i).val
  rw [← placed]
  unfold NormalType.realizeVertex
  rw [v.mapTotalSheet_realization (identityCosetToCoset g) (identityCosetToCoset_equivariant g)]
  let t : unitInterval :=
    ⟨(projectivePositions q (e i).val).val, (projectivePositions q (e i).val).property.1.le,
      (projectivePositions q (e i).val).property.2.le⟩
  exact congrArg (fun c : CoverCell v g 2 => c.realization (by decide) (edgeParameter c.base t))
    (preserves i).symm


/-- View an existing one-sided replacement with its actual marker positions. -/
def OneSidedPatternOnFragment.asPositioned
    {B : LocallyShortestAxis v a} {F : Set (CosetCover v (1 : G))}
    (P : OneSidedPatternOnFragment B g F) : PositionedOneSidedPatternOnFragment B.positions g F :=
  ⟨P.weight, P.pattern, P.noncoorientable, P.injective_edge, P.connected, P.compact, P.weight_le, P.markers⟩

/-- Equality of weights identifies the markers of the pattern with the
cut points in its fragment, preserving their projected edge cells. -/
theorem OneSidedPatternOnFragment.exists_marker_equiv_of_weight_eq
    {B : LocallyShortestAxis v a} {F : Set (CosetCover v (1 : G))}
    (P : OneSidedPatternOnFragment B g F)
    (equal : P.weight = (B.fragmentCutEdges F).ncard) :
    ∃ e : Fin P.weight ≃ B.fragmentCutEdges F, ∀ i,
      (cutEdgeCell v 1 (regularCutSide v a B.shore) (e i).val).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = P.pattern.edge i :=
  P.asPositioned.exists_marker_equiv_of_weight_eq equal

/-- At equality of weights the geometric vertices of the one-sided
pattern can be placed at the projections of the actual fragment cut points. -/
theorem OneSidedPatternOnFragment.exists_positions_projecting_cutPoints_of_weight_eq
    {B : LocallyShortestAxis v a} {F : Set (CosetCover v (1 : G))}
    (P : OneSidedPatternOnFragment B g F)
    (equal : P.weight = (B.fragmentCutEdges F).ncard) :
    ∃ (e : Fin P.weight ≃ B.fragmentCutEdges F) (p : Fin P.weight → EdgePosition),
      (∀ i, (cutEdgeCell v 1 (regularCutSide v a B.shore) (e i).val).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = P.pattern.edge i) ∧
      ∀ i, P.pattern.realizeVertex (projectivePositions p) i =
        v.mapTotalSheet (identityCosetToCoset g) (cutEdgePoint B.positions (e i).val) :=
  P.asPositioned.exists_positions_projecting_cutPoints_of_weight_eq equal


end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.OneSidedPatternOnFragment.exists_marker_equiv_of_weight_eq

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.OneSidedPatternOnFragment.exists_positions_projecting_cutPoints_of_weight_eq

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PositionedOneSidedPatternOnFragment.exists_marker_equiv_of_weight_eq
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PositionedOneSidedPatternOnFragment.exists_positions_projecting_cutPoints_of_weight_eq
