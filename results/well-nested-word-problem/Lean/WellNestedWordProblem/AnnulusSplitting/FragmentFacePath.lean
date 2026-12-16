import WellNestedWordProblem.AnnulusSplitting.ClippedFacePath
import WellNestedWordProblem.AnnulusSplitting.FragmentArcMarkers

/-! At equality of weights, the two marks of a new normal arc in a
face are joined there by a chain of original clipped segments. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentFacePath {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev} {a g : G}

local notation "Cover" => CosetCover v (1 : G)

theorem LocallyShortestAxis.clippedShoreBoundary_zero_subset_trace
    (A : LocallyShortestAxis v a) (g : G) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3) :
    clippedShoreBoundary (A.geometricSideOrbit g i) 0 ⊆ A.trace := by
  intro z inside
  have onBoundary := inside.1
  change z ∈ closure (A.geometricSideOrbit g i 0) \ A.geometricSideOrbit g i 0 at onBoundary
  rw [A.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace A.positions dim] at onBoundary
  exact onBoundary

set_option maxHeartbeats 4500000 in
/-- The polygonal path for a germ of the replacement pattern uses the
actual clipped pieces in a single lifted triangle. Its ends project
to the positions assigned by the saturated marker correspondence. -/
theorem PositionedOneSidedPatternOnFragment.exists_face_path_in_lift_of_weight_eq
    {A : PositionedRegularCut v a} {i : Bool} {p : CutEdge v a A.shore → EdgePosition}
    (Q : PositionedOneSidedPatternOnFragment A.positions g (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (weight : Q.weight = (A.fragmentCutEdges (clippedShoreBoundary (A.geometricSideOrbit g i) 0)).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (visible : ∀ f : CoverCell v 1 3,
      {n : ℤ | (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
        range (f.realization (by decide))).Nonempty}.Finite)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o)) :
    let π := v.mapTotalSheet (identityCosetToCoset g)
    ∃ q : Fin Q.weight → EdgePosition, ∀ (h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge)
      (f : CoverCell v 1 3),
      f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face →
      ∃ (active : Finset ℤ)
        (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f)
        (u w : ClippedOrbitFaceVertex arcs) (path : (clippedOrbitFaceGraph arcs).Walk u w),
        (∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
          range (f.realization (by decide))).Nonempty → n ∈ active) ∧
        π u.val = Q.pattern.realizeVertex (projectivePositions q) h.vertex ∧
        π w.val = Q.pattern.realizeVertex (projectivePositions q) (Q.pattern.other h).vertex ∧
        path.IsPath := by
  classical
  let S := A.geometricSideOrbit g i
  let F := clippedShoreBoundary S 0
  let sheet := identityCosetToCoset g
  let action := identityCosetToCoset_equivariant g
  let π := v.mapTotalSheet sheet
  obtain ⟨e, q, cells, points⟩ := Q.exists_positions_projecting_cutPoints_of_weight_eq weight
  refine ⟨q, ?_⟩
  intro h f face
  let value (k : Fin Q.weight) := Q.pattern.realizeVertex (projectivePositions q) k
  let finite := visible f
  let active := finite.toFinset
  have complete (n : ℤ) (hit : (clippedShoreBoundary S n ∩ range (f.realization (by decide))).Nonempty) :
      n ∈ active := finite.mem_toFinset.mpr hit
  let arcs (j : active) : ClippedOrbitFaceArc A g i j.val f :=
    (A.exists_clippedOrbitFaceArc positions distinct outside i dim nested last j.val f
      (finite.mem_toFinset.mp j.property)).some
  have faceInj : Set.InjOn π (range (f.realization (by decide))) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ same
    exact congrArg (f.realization (by decide))
      (Subtype.ext (congrArg (fun z : CosetCover v g => z.1.val) same))
  have lift (k : Fin Q.weight) (inc : (Q.pattern.edge k).Incidence h.face) :
      ∃ u : ClippedOrbitFaceVertex arcs, π u.val = value k ∧
        ∃ (j : active) (finish : Bool), (arcs j).IsTerminal finish ∧ clippedOrbitFaceEndpoint arcs j finish = u := by
    have incDown : (Q.pattern.edge k).Incidence (f.mapSheet sheet action) := face.symm ▸ inc
    obtain ⟨d, dIn, dDown⟩ := LiftedCell.exists_incident_preimage sheet action incDown
    have markIn : value k ∈ range ((Q.pattern.edge k).realization (by decide)) := ⟨_, rfl⟩
    have projectedEdge : value k ∈ range ((d.mapSheet sheet action).realization (by decide)) :=
      dDown.symm ▸ markIn
    obtain ⟨s, atS⟩ := projectedEdge
    let z := d.realization (by decide) s
    have projects : π z = value k := (v.mapTotalSheet_realization sheet action d (by decide) s).trans atS
    have edgeHit : z ∈ range (d.realization (by decide)) := ⟨s, rfl⟩
    have inFace : z ∈ range (f.realization (by decide)) :=
      mem_face_realization_of_incident_edge dIn edgeHit
    let y := cutEdgePoint A.positions (e k).val
    have inZero : y ∈ F := (e k).property
    have same : π y = π z := (points k).symm.trans projects.symm
    obtain ⟨j, eq⟩ := (mapTotalSheet_identityCosetToCoset_equal_iff g y z).mp same
    have slide (s : ℤ) (x : Cover) : regularDeckHomeomorph v (g ^ j) x ∈ S (s + j) ↔ x ∈ S s :=
      A.geometricSideOrbit_shift g i s j x
    have moved := (clippedShoreBoundary_move S _ slide 0 y).mpr inZero
    rw [zero_add, eq] at moved
    let n : active := ⟨j, complete j ⟨z, moved, inFace⟩⟩
    obtain ⟨finish, atEnd, endpoint⟩ := (arcs n).exists_terminal_of_mem_lifted_edge ⟨moved, inFace⟩ edgeHit
    exact ⟨clippedOrbitFaceEndpoint arcs n finish, (congrArg π endpoint).trans projects, ⟨n, finish, atEnd, rfl⟩⟩
  obtain ⟨u, first, startEnd⟩ := lift h.vertex h.property
  obtain ⟨w, second, _⟩ := lift (Q.pattern.other h).vertex (by
    rw [← Q.pattern.other_face h]
    exact (Q.pattern.other h).property)
  have ends (j : active) (finish : Bool) (terminal : (arcs j).IsTerminal finish) :
      clippedOrbitFaceEndpoint arcs j finish = u ∨ clippedOrbitFaceEndpoint arcs j finish = w := by
    let z := (arcs j).endpoint finish
    have onPiece := (arcs j).endpoint_in_clip_face finish
    obtain ⟨d, mark, inc⟩ := (arcs j).exists_mark_of_terminal terminal
    let c := cutEdgeCell v 1 _ d
    have onEdge : z ∈ range (c.realization (by decide)) := by
      change z = _ at mark
      rw [mark]
      exact cutEdgePoint_mem_edge_realization (A.orbitCutPositions g j.val) d
    have downEdge : π z ∈ range ((c.mapSheet sheet action).realization (by decide)) := by
      obtain ⟨s, atS⟩ := onEdge
      exact ⟨s, (v.mapTotalSheet_realization sheet action c (by decide) s).symm.trans (congrArg π atS)⟩
    have downInc : (c.mapSheet sheet action).Incidence h.face :=
      face ▸ LiftedCell.mapSheet_incidence sheet action inc
    have inProjection : π z ∈ π '' clippedShoreBoundary S j.val := mem_image_of_mem π onPiece.1
    have atZero := A.image_clippedShoreBoundary_eq_image_zero g i j.val
    change π '' clippedShoreBoundary S j.val = π '' F at atZero
    rw [atZero] at inProjection
    obtain ⟨z₀, inZero, same⟩ := inProjection
    have projectedIn : π z₀ ∈ range ((c.mapSheet sheet action).realization (by decide)) := by
      rw [same]
      exact downEdge
    have valueHit := Q.project_eq_arc_end_of_mem_incident_edge (A := A) e q cells points h
      (A.clippedShoreBoundary_zero_subset_trace g i dim inZero) inZero downInc projectedIn
    have uOn := clippedOrbitFaceVertex_mem_face arcs u
    have wOn := clippedOrbitFaceVertex_mem_face arcs w
    rcases valueHit with eqFirst | eqLast
    · exact Or.inl (Subtype.ext (faceInj onPiece.2 uOn (same.symm.trans (eqFirst.trans first.symm))))
    · exact Or.inr (Subtype.ext (faceInj onPiece.2 wOn (same.symm.trans (eqLast.trans second.symm))))
  obtain ⟨path, isPath⟩ := exists_clippedOrbitFacePath_between_terminals arcs positions distinct outside dim
    nested last complete u w startEnd ends
  exact ⟨active, arcs, u, w, path, complete, first, second, isPath⟩

theorem OneSidedPatternOnFragment.exists_face_path_in_lift_of_weight_eq
    {A : LocallyShortestAxis v a} {i : Bool} {p : CutEdge v a A.shore → EdgePosition}
    (Q : OneSidedPatternOnFragment A g (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (weight : Q.weight = (A.fragmentCutEdges (clippedShoreBoundary (A.geometricSideOrbit g i) 0)).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (P : AxisPoles m a) (H : AxisPoles m g)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o)) :
    let π := v.mapTotalSheet (identityCosetToCoset g)
    ∃ q : Fin Q.weight → EdgePosition, ∀ (h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge)
      (f : CoverCell v 1 3),
      f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face →
      ∃ (active : Finset ℤ)
        (arcs : ∀ j : active, ClippedOrbitFaceArc A.positioned g i j.val f)
        (u w : ClippedOrbitFaceVertex arcs) (path : (clippedOrbitFaceGraph arcs).Walk u w),
        (∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
          range (f.realization (by decide))).Nonempty → n ∈ active) ∧
        π u.val = Q.pattern.realizeVertex (projectivePositions q) h.vertex ∧
        π w.val = Q.pattern.realizeVertex (projectivePositions q) (Q.pattern.other h).vertex ∧
        path.IsPath :=
  Q.asPositioned.exists_face_path_in_lift_of_weight_eq (A := A.positioned) weight positions distinct outside dim
    (A.finite_clippedShoreBoundaries_in_face P H δ hyp apart i dim) nested last

/-- Each new arc has a lifted face with a polygonal path joining its
positioned ends. -/
theorem OneSidedPatternOnFragment.exists_face_path_of_weight_eq
    {A : LocallyShortestAxis v a} {i : Bool} {p : CutEdge v a A.shore → EdgePosition}
    (Q : OneSidedPatternOnFragment A g (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (weight : Q.weight = (A.fragmentCutEdges (clippedShoreBoundary (A.geometricSideOrbit g i) 0)).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (P : AxisPoles m a) (H : AxisPoles m g)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o)) :
    let π := v.mapTotalSheet (identityCosetToCoset g)
    ∃ q : Fin Q.weight → EdgePosition, ∀ h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge,
    ∃ (f : CoverCell v 1 3) (active : Finset ℤ)
      (arcs : ∀ j : active, ClippedOrbitFaceArc A.positioned g i j.val f)
      (u w : ClippedOrbitFaceVertex arcs) (path : (clippedOrbitFaceGraph arcs).Walk u w),
      f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face ∧
      π u.val = Q.pattern.realizeVertex (projectivePositions q) h.vertex ∧
      π w.val = Q.pattern.realizeVertex (projectivePositions q) (Q.pattern.other h).vertex ∧
      path.IsPath := by
  obtain ⟨q, paths⟩ := Q.exists_face_path_in_lift_of_weight_eq weight positions distinct outside dim
    P H δ hyp apart nested last
  obtain ⟨e, _, cells, _⟩ := Q.exists_positions_projecting_cutPoints_of_weight_eq weight
  refine ⟨q, fun h => ?_⟩
  have incident : ((cutEdgeCell v 1 (regularCutSide v a A.shore) (e h.vertex).val).mapSheet
      (identityCosetToCoset g) (identityCosetToCoset_equivariant g)).Incidence h.face := by
    rw [cells h.vertex]
    exact h.property
  obtain ⟨f, _, face⟩ := exists_face_lift_at_regular_edge
    (cutEdgeCell v 1 (regularCutSide v a A.shore) (e h.vertex).val) incident
  obtain ⟨active, arcs, u, w, path, _, first, second, isPath⟩ := paths h f face
  exact ⟨f, active, arcs, u, w, path, face, first, second, isPath⟩


set_option maxHeartbeats 2500000 in
/-- A lifted face that contains a clipped piece projects to a face
used by the replacement pattern at equal weight. -/
theorem PositionedOneSidedPatternOnFragment.exists_germ_over_clipped_face_of_weight_eq
    {A : PositionedRegularCut v a} {i : Bool} {p : CutEdge v a A.shore → EdgePosition}
    (Q : PositionedOneSidedPatternOnFragment A.positions g (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (weight : Q.weight = (A.fragmentCutEdges (clippedShoreBoundary (A.geometricSideOrbit g i) 0)).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (visible : ∀ f : CoverCell v 1 3,
      {n : ℤ | (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
        range (f.realization (by decide))).Nonempty}.Finite)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (f : CoverCell v 1 3)
    (hit : ∃ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
      range (f.realization (by decide))).Nonempty) :
    ∃ h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge,
      f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face := by
  classical
  let S := A.geometricSideOrbit g i
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let finite := visible f
  let active := finite.toFinset
  have complete (n : ℤ) (inside : (clippedShoreBoundary S n ∩ range (f.realization (by decide))).Nonempty) :
      n ∈ active := finite.mem_toFinset.mpr inside
  let arcs (j : active) : ClippedOrbitFaceArc A g i j.val f :=
    (A.exists_clippedOrbitFaceArc positions distinct outside i dim nested last j.val f
      (finite.mem_toFinset.mp j.property)).some
  obtain ⟨n, hit⟩ := hit
  obtain ⟨j, finish, terminal⟩ := exists_terminal_in_nonempty_clippedOrbitFace arcs positions distinct outside dim
    nested last complete ⟨n, complete n hit⟩
  let x := (arcs j).endpoint finish
  obtain ⟨d, fromEdge, inc⟩ := (arcs j).exists_mark_of_terminal terminal
  let cell := cutEdgeCell v 1 _ d
  let projCell := cell.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
  let F := f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
  have xEdge : x ∈ range (cell.realization (by decide)) := by
    change x = cutEdgePoint (A.orbitCutPositions g j.val) d at fromEdge
    rw [fromEdge]
    exact cutEdgePoint_mem_edge_realization (A.orbitCutPositions g j.val) d
  have projectsEdge : π x ∈ range (projCell.realization (by decide)) := by
    obtain ⟨s, atS⟩ := xEdge
    exact ⟨s, (v.mapTotalSheet_realization (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
      cell (by decide) s).symm.trans (congrArg π atS)⟩
  have xProj : π x ∈ π '' clippedShoreBoundary S j.val :=
    mem_image_of_mem π ((arcs j).endpoint_in_clip_face finish).1
  rw [A.image_clippedShoreBoundary_eq_image_zero g i j.val] at xProj
  obtain ⟨y, inZero, equal⟩ := xProj
  have yEdge : π y ∈ range (projCell.realization (by decide)) := by
    change π y = π x at equal
    rw [equal]
    exact projectsEdge
  obtain ⟨edge, yFromEdge, proj⟩ := exists_cutEdgePoint_of_projected_trace_in_edge A.positions
    (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
    (A.clippedShoreBoundary_zero_subset_trace g i dim inZero) yEdge
  obtain ⟨e, _, cells, _⟩ := Q.exists_positions_projecting_cutPoints_of_weight_eq weight
  have inFragment : cutEdgePoint A.positions edge ∈ clippedShoreBoundary S 0 := by
    rw [yFromEdge]
    exact inZero
  let mark : A.fragmentCutEdges (clippedShoreBoundary S 0) := ⟨edge, inFragment⟩
  let k := e.symm mark
  have marked : Q.pattern.edge k = projCell := by
    rw [← cells, e.apply_symm_apply]
    exact proj
  have projectedInc : projCell.Incidence F :=
    LiftedCell.mapSheet_incidence (identityCosetToCoset g) (identityCosetToCoset_equivariant g) inc
  exact ⟨⟨(k, F), marked.symm ▸ projectedInc⟩, rfl⟩

theorem OneSidedPatternOnFragment.exists_germ_over_clipped_face_of_weight_eq
    {A : LocallyShortestAxis v a} {i : Bool} {p : CutEdge v a A.shore → EdgePosition}
    (Q : OneSidedPatternOnFragment A g (clippedShoreBoundary (A.geometricSideOrbit g i) 0))
    (weight : Q.weight = (A.fragmentCutEdges (clippedShoreBoundary (A.geometricSideOrbit g i) 0)).ncard)
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (P : AxisPoles m a) (H : AxisPoles m g)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (f : CoverCell v 1 3)
    (hit : ∃ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
      range (f.realization (by decide))).Nonempty) :
    ∃ h : Germ (LiftIncidence v (Geometry.Schreier.Vertex g)) Q.pattern.edge,
      f.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g) = h.face :=
  Q.asPositioned.exists_germ_over_clipped_face_of_weight_eq (A := A.positioned) weight positions distinct outside dim
    (A.finite_clippedShoreBoundaries_in_face P H δ hyp apart i dim) nested last f hit

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
