import WellNestedWordProblem.AnnulusSplitting.FragmentPositions
import WellNestedWordProblem.AnnulusSplitting.OrbitCutPositions

/-! Projecting an alternating boundary to its cyclic cover identifies
the translates of its initial fragment. At equality of weights a
cut point in that fragment supplies the corresponding pattern mark. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentArcMarkers {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}

local notation "Cover" => CosetCover v (1 : G)

/-- Every point of an orbit fragment has the same projection as a
point of the initial fragment. -/
theorem PositionedRegularCut.image_clippedShoreBoundary_eq_image_zero (A : PositionedRegularCut v a)
    (g : G) (i : Bool) (n : ℤ) :
    let S := A.geometricSideOrbit g i
    let π := v.mapTotalSheet (identityCosetToCoset g)
    π '' clippedShoreBoundary S n = π '' clippedShoreBoundary S 0 := by
  let S := A.geometricSideOrbit g i
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let move := regularDeckHomeomorph v (g ^ n)
  have shift (j : ℤ) (x : Cover) : move x ∈ S (j + n) ↔ x ∈ S j :=
    A.geometricSideOrbit_shift g i j n x
  have transport (x : Cover) : move x ∈ clippedShoreBoundary S n ↔ x ∈ clippedShoreBoundary S 0 := by
    simpa only [zero_add] using clippedShoreBoundary_move S move shift 0 x
  have fixed (x : Cover) : π x = π (move x) :=
    (mapTotalSheet_identityCosetToCoset_equal_iff g x (move x)).mpr ⟨n, rfl⟩
  change π '' clippedShoreBoundary S n = π '' clippedShoreBoundary S 0
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, inside, rfl⟩
    obtain ⟨y, rfl⟩ := move.surjective x
    exact ⟨y, (transport y).mp inside, fixed y⟩
  · rintro _ ⟨x, inside, rfl⟩
    exact ⟨move x, (transport x).mpr inside, (fixed x).symm⟩

theorem LocallyShortestAxis.image_clippedShoreBoundary_eq_image_zero (A : LocallyShortestAxis v a)
    (g : G) (i : Bool) (n : ℤ) :
    let S := A.geometricSideOrbit g i
    let π := v.mapTotalSheet (identityCosetToCoset g)
    π '' clippedShoreBoundary S n = π '' clippedShoreBoundary S 0 :=
  A.positioned.image_clippedShoreBoundary_eq_image_zero g i n

/-- A cut point lies on the realization of its cut edge. -/
theorem cutEdgePoint_mem_edge_realization {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) :
    cutEdgePoint p e ∈ range ((cutEdgeCell v a S e).realization (by decide)) := by
  have eq := geodesicVertex_eq_liftedEdgePoint v p e
  change (cutNormalType v a S).realizeVertex (projectivePositions (fun k => cutCoordinate v a k (p k))) e =
    cutEdgePoint p e at eq
  rw [← eq]
  exact ⟨_, rfl⟩

/-- Realization of an incident edge is contained in the face. -/
theorem mem_face_realization_of_incident_edge {edge : CoverCell v a 2} {f : CoverCell v a 3}
    (incidence : edge.Incidence f) {x : CosetCover v a}
    (onEdge : x ∈ range (edge.realization (by decide))) :
    x ∈ range (f.realization (by decide)) := by
  obtain ⟨z, eq⟩ := onEdge
  let w : simplex f.base.val :=
    ⟨z.val, z.property.1, z.property.2.1, fun i out => z.property.2.2 i (fun h => out (incidence.base_subset h))⟩
  exact ⟨w, (LiftedCell.realization_incidence (by decide) (by decide) incidence z w rfl).symm.trans eq⟩

omit [Fintype V] in
/-- The star at a regular edge projects bijectively onto the star at
its image, so an incident face lifts incident to that edge. -/
theorem exists_face_lift_at_regular_edge (e : CoverCell v 1 2) {f : CoverCell v g 3}
    (inc : (e.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g)).Incidence f) :
    ∃ d : CoverCell v 1 3, e.Incidence d ∧
      d.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = f := by
  let cover := LiftedCell.sheetIncidenceCover (identityCosetToCoset g) (identityCosetToCoset_equivariant g) v
  obtain ⟨⟨d, hd⟩, eq⟩ := (cover.star_bijective e).2 ⟨f, inc⟩
  exact ⟨d, hd, congrArg Subtype.val eq⟩

set_option maxHeartbeats 900000 in
/-- A projected marked point on a side of a pattern's face is one
of the two positioned arc endpoints in that face, at equal weight. -/
theorem PositionedOneSidedPatternOnFragment.project_eq_arc_end_of_mem_incident_edge
    {A : PositionedRegularCut v a} {F : Set Cover} (Q : PositionedOneSidedPatternOnFragment A.positions g F)
    (e : Fin Q.weight ≃ A.fragmentCutEdges F) (p : Fin Q.weight → EdgePosition)
    (cells : ∀ k, (cutEdgeCell v 1 (regularCutSide v a A.shore) (e k).val).mapSheet
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = Q.pattern.edge k)
    (points : ∀ k, Q.pattern.realizeVertex (projectivePositions p) k =
      v.mapTotalSheet (identityCosetToCoset g) (cutEdgePoint A.positions (e k).val))
    (h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge)
    {z : Cover} (onTrace : z ∈ A.trace) (inFragment : z ∈ F)
    {c : CoverCell v g 2} (inc : c.Incidence h.face)
    (inside : v.mapTotalSheet (identityCosetToCoset g) z ∈ range (c.realization (by decide))) :
    v.mapTotalSheet (identityCosetToCoset g) z =
        Q.pattern.realizeVertex (projectivePositions p) h.vertex ∨
      v.mapTotalSheet (identityCosetToCoset g) z =
        Q.pattern.realizeVertex (projectivePositions p) (Q.pattern.other h).vertex := by
  obtain ⟨d, isPoint, cell⟩ := exists_cutEdgePoint_of_projected_trace_in_edge
    A.positions (identityCosetToCoset g) (identityCosetToCoset_equivariant g) onTrace inside
  have here : cutEdgePoint A.positions d ∈ F := by rw [isPoint]; exact inFragment
  let k : A.fragmentCutEdges F := ⟨d, here⟩
  let marker := e.symm k
  have atK : e marker = k := e.apply_symm_apply k
  have atCell := (cells marker).symm
  rw [atK] at atCell
  have eqEdge : Q.pattern.edge marker = c := atCell.trans cell
  let germ : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge := ⟨(marker, h.face), eqEdge.symm ▸ inc⟩
  have projected : v.mapTotalSheet (identityCosetToCoset g) z =
      Q.pattern.realizeVertex (projectivePositions p) germ.vertex := by
    change _ = Q.pattern.realizeVertex (projectivePositions p) marker
    rw [points, atK]
    exact congrArg (v.mapTotalSheet (identityCosetToCoset g)) isPoint.symm
  rcases unique_arc_in_face_of_edge_injective Q.injective_edge (g := h) (h := germ) rfl with first | last
  · exact Or.inl (first ▸ projected)
  · exact Or.inr (last ▸ projected)

theorem OneSidedPatternOnFragment.project_eq_arc_end_of_mem_incident_edge
    {A : LocallyShortestAxis v a} {F : Set Cover} (Q : OneSidedPatternOnFragment A g F)
    (e : Fin Q.weight ≃ A.fragmentCutEdges F) (p : Fin Q.weight → EdgePosition)
    (cells : ∀ k, (cutEdgeCell v 1 (regularCutSide v a A.shore) (e k).val).mapSheet
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = Q.pattern.edge k)
    (points : ∀ k, Q.pattern.realizeVertex (projectivePositions p) k =
      v.mapTotalSheet (identityCosetToCoset g) (cutEdgePoint A.positions (e k).val))
    (h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge)
    {z : Cover} (onTrace : z ∈ A.trace) (inFragment : z ∈ F)
    {c : CoverCell v g 2} (inc : c.Incidence h.face)
    (inside : v.mapTotalSheet (identityCosetToCoset g) z ∈ range (c.realization (by decide))) :
    v.mapTotalSheet (identityCosetToCoset g) z =
        Q.pattern.realizeVertex (projectivePositions p) h.vertex ∨
      v.mapTotalSheet (identityCosetToCoset g) z =
        Q.pattern.realizeVertex (projectivePositions p) (Q.pattern.other h).vertex :=
  Q.asPositioned.project_eq_arc_end_of_mem_incident_edge (A := A.positioned) e p cells points h
    onTrace inFragment inc inside

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
