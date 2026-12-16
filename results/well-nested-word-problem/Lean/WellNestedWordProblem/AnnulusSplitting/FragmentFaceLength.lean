import WellNestedWordProblem.AnnulusSplitting.FaceArcMetric
import WellNestedWordProblem.AnnulusSplitting.FragmentFacePath

/-! The hyperbolic length of a replacement face arc is bounded by
the sum of the lengths of the original pieces in that face. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary SimpleGraph
open scoped UpperHalfPlane BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentFaceLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a g : G}
variable {A : PositionedRegularCut v a} {i : Bool} {f : CoverCell v 1 3} {active : Finset ℤ}
variable (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f)

theorem clippedOrbitFaceVertex_inTriangle (x : ClippedOrbitFaceVertex arcs) :
    InTriangle (faceCoordinates f.base x.val.1.val) := by
  obtain ⟨j, b, equal⟩ := x.property
  change (arcs j).endpoint b = x.val at equal
  rw [← equal]
  exact (arcs j).point_inTriangle (if b then (arcs j).hi else (arcs j).lo)

/-- Read a vertex of the segment graph as a point of its ideal triangle. -/
def clippedOrbitFaceIdealPoint (x : ClippedOrbitFaceVertex arcs) : ℍ :=
  faceIdealPoint f.base x.val.1.val (clippedOrbitFaceVertex_inTriangle arcs x)

theorem coordinates_clippedOrbitFaceIdealPoint (x : ClippedOrbitFaceVertex arcs) :
    coordinates (clippedOrbitFaceIdealPoint arcs x) = faceCoordinates f.base x.val.1.val :=
  coordinates_faceIdealPoint _ _ _

theorem sum_walk_darts_le_sum_clippedOrbitFaceLengths {u w : ClippedOrbitFaceVertex arcs}
    (walk : (clippedOrbitFaceGraph arcs).Walk u w) (trail : walk.IsTrail) :
    (walk.darts.map (fun d =>
      dist (clippedOrbitFaceIdealPoint arcs d.fst) (clippedOrbitFaceIdealPoint arcs d.snd))).sum ≤
      ∑ j : active, (arcs j).hyperbolicLength := by
  classical
  exact sum_walk_darts_le_sum_faceSegments (clippedOrbitFaceEndpoint arcs · false)
    (clippedOrbitFaceEndpoint arcs · true) _ (clippedOrbitFaceIdealPoint arcs) walk trail

/-- A missing original segment gives a strict saving relative to the
full sum in the face. -/
theorem dist_lt_sum_clippedOrbitFaceLengths_of_omitted {u w : ClippedOrbitFaceVertex arcs}
    (walk : (clippedOrbitFaceGraph arcs).Walk u w) (trail : walk.IsTrail) {j : active}
    (omitted : Sym2.mk (clippedOrbitFaceEndpoint arcs j false) (clippedOrbitFaceEndpoint arcs j true) ∉ walk.edges) :
    dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) <
      ∑ k : active, (arcs k).hyperbolicLength :=
  dist_lt_sum_faceSegments_of_notMem_edges (clippedOrbitFaceEndpoint arcs · false)
    (clippedOrbitFaceEndpoint arcs · true) _ (clippedOrbitFaceIdealPoint arcs) walk trail omitted
    (arcs j).hyperbolicLength_pos

/-- A strict triangle inequality at one corner gives a strict saving
for the chord across the face. -/
theorem dist_lt_sum_clippedOrbitFaceLengths_of_corner
    {u x y z w : ClippedOrbitFaceVertex arcs}
    (before : (clippedOrbitFaceGraph arcs).Walk u x)
    (left : (clippedOrbitFaceGraph arcs).Adj x y) (right : (clippedOrbitFaceGraph arcs).Adj y z)
    (after : (clippedOrbitFaceGraph arcs).Walk z w)
    (trail : (before.append (.cons left (.cons right after))).IsTrail)
    (strict : dist (clippedOrbitFaceIdealPoint arcs x) (clippedOrbitFaceIdealPoint arcs z) <
      dist (clippedOrbitFaceIdealPoint arcs x) (clippedOrbitFaceIdealPoint arcs y) +
        dist (clippedOrbitFaceIdealPoint arcs y) (clippedOrbitFaceIdealPoint arcs z)) :
    dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) <
      ∑ j : active, (arcs j).hyperbolicLength :=
  (dist_lt_sum_walk_darts_of_corner (clippedOrbitFaceIdealPoint arcs) before left right after strict).trans_le
    (sum_walk_darts_le_sum_clippedOrbitFaceLengths arcs _ trail)

/-- In the shared ideal chart of a lifted face, the projected
endpoints determine the length of the replacement germ. -/
theorem germLength_eq_dist_of_projected_clipped_endpoints
    {P : Type} (pattern : NormalType (LiftIncidence v (Geometry.Schreier.Vertex g)) P)
    (q : P → EdgePosition) (h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) pattern.edge)
    {u w : ClippedOrbitFaceVertex arcs}
    (face : f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face)
    (first : v.mapTotalSheet (identityCosetToCoset g) u.val =
      pattern.realizeVertex (projectivePositions q) h.vertex)
    (second : v.mapTotalSheet (identityCosetToCoset g) w.val =
      pattern.realizeVertex (projectivePositions q) (pattern.other h).vertex) :
    pattern.germLength (liftedHyperbolicCost v g) q h =
      dist (clippedOrbitFaceIdealPoint arcs u) (clippedOrbitFaceIdealPoint arcs w) := by
  have base : f.base = h.face.base := congrArg LiftedCell.base face
  have firstPoint : clippedOrbitFaceIdealPoint arcs u = idealPoint pattern q h := by
    apply coordinates_injective
    rw [coordinates_clippedOrbitFaceIdealPoint, idealPoint_coordinates, ← base]
    exact congrArg (fun z : CosetCover v g => faceCoordinates f.base z.1.val) first
  have secondPoint : clippedOrbitFaceIdealPoint arcs w = idealPoint pattern q (pattern.other h) := by
    apply coordinates_injective
    rw [coordinates_clippedOrbitFaceIdealPoint, idealPoint_coordinates, pattern.other_face h, ← base]
    exact congrArg (fun z : CosetCover v g => faceCoordinates f.base z.1.val) second
  rw [germLength_eq_ideal_dist, firstPoint, secondPoint]

set_option maxHeartbeats 1800000 in
/-- If the replacement pattern has all the available marks, its
germ lengths admit an upper bound by the old clipped segments in
the corresponding lifted triangles, using a single set of positions. -/
theorem OneSidedPatternOnFragment.exists_face_length_bound_of_weight_eq
    {A : LocallyShortestAxis v a}
    {p : CutEdge v a A.shore → EdgePosition}
    (Q : OneSidedPatternOnFragment A g (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (weight : Q.weight = (A.fragmentCutEdges (clippedShoreBoundary (A.geometricSideOrbit g i) 0)).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (P : AxisPoles m a) (H : AxisPoles m g)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : CosetCover v (1 : G), ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o)) :
    ∃ q : Fin Q.weight → EdgePosition, ∀ h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge,
    ∃ (f : CoverCell v 1 3) (active : Finset ℤ)
      (arcs : ∀ j : active, ClippedOrbitFaceArc A.positioned g i j.val f),
      f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face ∧
      Q.pattern.germLength (liftedHyperbolicCost v g) q h ≤ ∑ j : active, (arcs j).hyperbolicLength := by
  obtain ⟨q, paths⟩ := Q.exists_face_path_of_weight_eq weight positions distinct outside dim P H δ hyp apart nested last
  refine ⟨q, fun h => ?_⟩
  obtain ⟨f, active, arcs, u, w, path, face, first, second, isPath⟩ := paths h
  refine ⟨f, active, arcs, face, ?_⟩
  rw [germLength_eq_dist_of_projected_clipped_endpoints arcs Q.pattern q h face first second]
  exact (dist_le_sum_walk_darts (clippedOrbitFaceIdealPoint arcs) path).trans
    (sum_walk_darts_le_sum_clippedOrbitFaceLengths arcs path isPath.isTrail)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
