import WellNestedWordProblem.AnnulusSplitting.FiniteCornerContact
import WellNestedWordProblem.AnnulusSplitting.PositionedCrossing
import WellNestedWordProblem.AnnulusSplitting.ChartSegments

/-! A strict order of the first variations at a shared endpoint gives
a component of the complement whose closure is noncompact and contains
that endpoint. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusContactComponents {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)

local notation "Face" => CoverCell v (1 : G) 3
local notation "Ω" => (cutGeodesicTrace v 1 pA ∪ cutGeodesicTrace v 1 pB)ᶜ

theorem LocallyShortestRegularCut.infinite_contact_component
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {eA : CutEdge v 1 A} {eB : CutEdge v 1 B} (agrees : cutEdgesCoincide v 1 pA pB eA eB)
    {f : Face} (incident : (cutEdgeCell v 1 A eA).Incidence f)
    (strict : cutFaceVariation v 1 pA eA f (sideCoordinate (pA eA)) <
      cutFaceVariation v 1 pB eB f (sideCoordinate (pA eA))) :
    ((cutDifferenceGraph v pA pB).connectedComponentMk (.triangle f)).supp.Infinite := by
  apply cutDifferenceComponent_infinite_of_corner_impossible v pA pB
  intro F C L faces finite vertexSupport edgeSupport subset closed whichVertices sort_on_face keep_off_faces inFaces inF
  obtain ⟨i,_,first,_⟩ := (cutEdgeCell_incident_iff v 1 A).mp incident
  have touched : eA.val ∈ touchingEdges (liftedGraph v (1 : G)) F :=
    ⟨eA.property.1,Or.inl (first ▸ inF i)⟩
  exact LocallyShortestRegularCut.not_strict_contact_in_finite_corner v pA pB minA minB finite
    vertexSupport edgeSupport subset closed whichVertices sort_on_face keep_off_faces agrees touched inFaces incident strict

private theorem shared_endpoint_in_face
    {eA : CutEdge v 1 A} {eB : CutEdge v 1 B} (agrees : cutEdgesCoincide v 1 pA pB eA eB)
    {f : Face} (incident : (cutEdgeCell v 1 A eA).Incidence f) :
    ∃ q : simplex f.base.val,
      f.realization (by decide) q = cutVertex v 1 (projectivePositions pA) eA ∧
        f.realization (by decide) q ∈ cutGeodesicTrace v 1 pA ∩ cutGeodesicTrace v 1 pB := by
  obtain ⟨i,j,first,last⟩ := (cutEdgeCell_incident_iff v 1 A).mp incident
  let r := projectivePositions pA eA
  let t : unitInterval := ⟨r.val,r.property.1.le,r.property.2.le⟩
  have chart := liftedEdgePoint_eq_face_path v 1 eA.property.1 incident first last t
  have same := liftedEdgePoint_congr v 1 eA.property.1 eB.property.1 agrees.1 t
  refine ⟨simplexPath (faceVertex (K := K) i.property) (faceVertex (K := K) j.property) t,
    chart.symm.trans (cutVertex_eq_liftedEdgePoint v 1 eA r).symm,?_,?_⟩
  · rw [← chart,liftedEdgePoint_mem_cutGeodesicTrace_iff]
    rfl
  · rw [← chart,same,liftedEdgePoint_mem_cutGeodesicTrace_iff]
    exact congrArg (fun x : EdgePosition => sideParameter x.val) agrees.2

/-- A strict contact of two locally shortest cuts lies in the closure
of a component on the selected side, and that closure is noncompact. -/
theorem LocallyShortestRegularCut.exists_contact_in_noncompact_closure
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {eA : CutEdge v 1 A} {eB : CutEdge v 1 B} (agrees : cutEdgesCoincide v 1 pA pB eA eB)
    {f : Face} (incident : (cutEdgeCell v 1 A eA).Incidence f)
    (strict : cutFaceVariation v 1 pA eA f (sideCoordinate (pA eA)) <
      cutFaceVariation v 1 pB eB f (sideCoordinate (pA eA))) :
    ∃ x ∈ cutDifferenceInTriangle v pA pB f,
      cutVertex v 1 (projectivePositions pA) eA ∈ closure (connectedComponentIn Ω x) ∧
        ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  have unbounded := LocallyShortestRegularCut.infinite_contact_component v pA pB minA minB agrees incident strict
  obtain ⟨x,hx⟩ := triangleDifference_nonempty_of_infinite_component v pA pB unbounded
  obtain ⟨q,atQ,hit⟩ := shared_endpoint_in_face v pA pB agrees incident
  exact ⟨x,hx,atQ ▸ mem_closure_complement_component_of_triangleIntersection v pA pB hit hx,
    no_compact_difference_component_closure v pA pB unbounded hx⟩

/-- Different partners at a common endpoint force two incident
triangles with opposite choices of the difference region. The
corresponding components both have noncompact closure at the endpoint. -/
theorem LocallyShortestRegularCut.contact_regions_on_both_sides
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {eA : CutEdge v 1 A} {eB : CutEdge v 1 B} (agrees : cutEdgesCoincide v 1 pA pB eA eB)
    {f : Face} (incident : (cutEdgeCell v 1 A eA).Incidence f)
    (different : ¬ ∃ (dA : CutEdge v 1 A) (dB : CutEdge v 1 B),
      (cutEdgeCell v 1 A dA).Incidence f ∧ (cutEdgeCell v 1 B dB).Incidence f ∧
      dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v 1 pA pB dA dB) :
    let z := cutVertex v 1 (projectivePositions pA) eA
    ∃ g h : Face, g ≠ h ∧ (cutEdgeCell v 1 A eA).Incidence g ∧ (cutEdgeCell v 1 A eA).Incidence h ∧
      ∃ x ∈ cutDifferenceInTriangle v pA pB g, ∃ y ∈ cutDifferenceInTriangle v pB pA h,
        z ∈ closure (connectedComponentIn Ω x) ∧ z ∈ closure (connectedComponentIn Ω y) ∧
          ¬ IsCompact (closure (connectedComponentIn Ω x)) ∧ ¬ IsCompact (closure (connectedComponentIn Ω y)) := by
  dsimp only
  obtain ⟨⟨g,gMember,gOrder⟩,⟨h,hMember,hOrder⟩⟩ :=
    LocallyShortestRegularCut.opposite_variations_at_common_endpoint v minA minB agrees incident different
  have g_ne_h : g ≠ h := fun eq => (eq ▸ gOrder).not_gt hOrder
  have gInc := (mem_regularCutEdgeFaces_iff v eA g).mp gMember
  have hInc := (mem_regularCutEdgeFaces_iff v eA h).mp hMember
  have hIncB : (cutEdgeCell v 1 B eB).Incidence h := cutEdgeCell_congr v 1 eA eB agrees.1 ▸ hInc
  have hOrderB : cutFaceVariation v 1 pB eB h (sideCoordinate (pB eB)) <
      cutFaceVariation v 1 pA eA h (sideCoordinate (pB eB)) := by
    rw [← agrees.2]
    exact hOrder
  obtain ⟨x,hx,xClose,xNoncompact⟩ :=
    LocallyShortestRegularCut.exists_contact_in_noncompact_closure v pA pB minA minB agrees gInc gOrder
  obtain ⟨y,hy,yClose,yNoncompact⟩ :=
    LocallyShortestRegularCut.exists_contact_in_noncompact_closure v pB pA minB minA
      (cutEdgesCoincide_symm v 1 agrees) hIncB hOrderB
  have point : cutVertex v 1 (projectivePositions pA) eA = cutVertex v 1 (projectivePositions pB) eB := by
    let r := projectivePositions pA eA
    let s := projectivePositions pB eB
    let u : unitInterval := ⟨r.val,r.property.1.le,r.property.2.le⟩
    let w : unitInterval := ⟨s.val,s.property.1.le,s.property.2.le⟩
    have parameter : u = w := Subtype.ext (congrArg (fun p : EdgePosition => sideParameter p.val) agrees.2)
    exact (cutVertex_eq_liftedEdgePoint v 1 eA r).trans
      ((liftedEdgePoint_congr v 1 eA.property.1 eB.property.1 agrees.1 u).trans
        ((congrArg (liftedEdgePoint v 1 eB.property.1) parameter).trans
          (cutVertex_eq_liftedEdgePoint v 1 eB s).symm))
  have complement : (cutGeodesicTrace v 1 pB ∪ cutGeodesicTrace v 1 pA)ᶜ = Ω := by rw [union_comm]
  rw [complement,← point] at yClose
  rw [complement] at yNoncompact
  exact ⟨g,h,g_ne_h,gInc,hInc,x,hx,y,hy,xClose,yClose,xNoncompact,yNoncompact⟩

/-- A component in the selected corner whose closure approaches a point
carrying the first endpoint of an opposed edge cannot be compact. -/
theorem LocallyShortestRegularCut.no_compact_closure_at_active_opposed_edge
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {u w : V × Geometry.Schreier.Vertex (1 : G)} (hu : u ∈ A \ B) (hw : w ∈ B \ A)
    (edge : (liftedGraph v (1 : G)).Adj u w) {x z : CosetCover v (1 : G)}
    (sideA : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 pA true)
    (sideB : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 pB false)
    (active : activeVertex v 1 z u) (near : z ∈ closure (connectedComponentIn Ω x)) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  let origin := (fiberAtVertex v (1 : G) u.1 u.2).val
  obtain ⟨y,atU,inComp⟩ := mem_closure_iff.mp near {y | activeVertex v 1 y u}
    (isOpen_activeVertex v 1 u) active
  obtain ⟨c,q,hq⟩ := exists_cutChart_realization v 1 dim y
  have atChart := CutChart.hasVertex_of_active (t := q) (hq.symm ▸ atU)
  obtain ⟨r,hr⟩ := c.mem_range_of_has_active (z := origin) (fun vertex active =>
    (activeVertex_at_liftedVertex v 1 active).symm ▸ atChart)
  have uA := (vertex_mem_cutGeodesicSide_iff v 1 pA true u).mpr hu.1
  have uB := (vertex_mem_cutGeodesicSide_iff v 1 pB false u).mpr hu.2
  have qa := (realize_mem_cutGeodesicSide_iff v 1 pA true c q).mp (hq.symm ▸ sideA inComp)
  have qb := (realize_mem_cutGeodesicSide_iff v 1 pB false c q).mp (hq.symm ▸ sideB inComp)
  have ra := (realize_mem_cutGeodesicSide_iff v 1 pA true c r).mp (hr.symm ▸ uA)
  have rb := (realize_mem_cutGeodesicSide_iff v 1 pB false c r).mp (hr.symm ▸ uB)
  have join : JoinedIn Ω y origin := by
    rw [←hq,←hr]
    refine ⟨(c.parameterPath q r).map c.realize.continuous,fun t bad => ?_⟩
    have aSide : c.realize (c.parameterPath q r t) ∈ cutGeodesicSide v 1 pA true := by
      apply (realize_mem_cutGeodesicSide_iff v 1 pA true c (c.parameterPath q r t)).mpr
      rw [c.parameterPath_level]
      exact onCutSide_interpolate true qa ra t
    have bSide : c.realize (c.parameterPath q r t) ∈ cutGeodesicSide v 1 pB false := by
      apply (realize_mem_cutGeodesicSide_iff v 1 pB false c (c.parameterPath q r t)).mpr
      rw [c.parameterPath_level]
      exact onCutSide_interpolate false qb rb t
    exact bad.elim (cutGeodesicSide_subset_compl v 1 pA true aSide)
      (cutGeodesicSide_subset_compl v 1 pB false bSide)
  have inside := connectedComponentIn_subset Ω x inComp
  have within : pathComponentIn Ω y ⊆ connectedComponentIn Ω y :=
    (isPathConnected_pathComponentIn inside).isConnected.2.subset_connectedComponentIn
      (mem_pathComponentIn_self inside) pathComponentIn_subset
  have originIn : origin ∈ connectedComponentIn Ω x := by
    rw [connectedComponentIn_eq inComp]
    exact within join
  rw [connectedComponentIn_eq originIn]
  exact no_compact_difference_component_closure_of_point v pA pB
    (LocallyShortestRegularCut.infinite_cutDifference_component_of_opposed_edge v pA pB minA minB hu hw edge)
    (show origin ∈ (CutDifferenceCell.vertex u hu).points v pA pB from rfl)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.infinite_contact_component
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.exists_contact_in_noncompact_closure
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.contact_regions_on_both_sides
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_closure_at_active_opposed_edge
