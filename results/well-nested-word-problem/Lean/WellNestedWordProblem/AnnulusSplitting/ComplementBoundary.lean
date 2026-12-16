import WellNestedWordProblem.AnnulusSplitting.LocalSides
import WellNestedWordProblem.AnnulusSplitting.PositionedCrossing

/-! When two connected traces meet, every complementary component
approaches their intersection. The local comparison in a transverse
triangle then rules out compact closures. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusComplementBoundary {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)

theorem isOpen_connectedComponentIn_cover (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {W : Set (CosetCover v a)} (openW : IsOpen W) (x : CosetCover v a) :
    IsOpen (connectedComponentIn W x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U,sub,openU,inU,joined⟩ := exists_isOpen_isPathConnected_cover_subset v a dim openW
    (connectedComponentIn_subset W x hy)
  have within := joined.isConnected.2.subset_connectedComponentIn inU sub
  rw [←connectedComponentIn_eq hy] at within
  exact Filter.mem_of_superset (openU.mem_nhds inU) within

variable {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a A → EdgePosition) (q : CutEdge v a B → EdgePosition)

local notation "X" => cutGeodesicTrace v a p
local notation "Y" => cutGeodesicTrace v a q
local notation "Ω" => (X ∪ Y)ᶜ

/-- The closure of a component propagates along the first trace wherever
the other trace is locally contained in it. -/
theorem exists_open_inter_trace_subset_closure_component_of_locally_contained
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {x z : CosetCover v a} (hx : z ∈ closure (connectedComponentIn Ω x))
    (inX : z ∈ X) {W : Set (CosetCover v a)} (openW : IsOpen W) (inW : z ∈ W) (contained : W ∩ Y ⊆ X) :
    ∃ U : Set (CosetCover v a), IsOpen U ∧ z ∈ U ∧ U ∩ X ⊆ closure (connectedComponentIn Ω x) := by
  let C := connectedComponentIn Ω x
  have outsideX : C ⊆ Xᶜ := fun _ hy hz => connectedComponentIn_subset Ω x hy (Or.inl hz)
  obtain ⟨side,oneSide⟩ := exists_cutGeodesicSide_of_preconnected v a p dim
    isPreconnected_connectedComponentIn outsideX
  let Side := cutGeodesicSide v a p side
  obtain ⟨U,sub,openU,inU,joined⟩ := exists_isOpen_isPathConnected_inter_cutGeodesicSide
    v a p dim side inX openW inW
  obtain ⟨y,hyU,hyC⟩ := mem_closure_iff.mp hx U openU inU
  have small : U ∩ Side ⊆ Ω := by
    intro w hw bad
    have off := cutGeodesicSide_subset_compl v a p side hw.2
    exact bad.elim off (fun onY => off (contained ⟨sub hw.1,onY⟩))
  have reaches := joined.isConnected.2.subset_connectedComponentIn ⟨hyU,oneSide hyC⟩ small
  rw [←connectedComponentIn_eq hyC] at reaches
  exact ⟨U,openU,inU,fun y hy => closure_mono reaches
    (mem_closure_open_inter_cutGeodesicSide v a p dim side openU hy.2 hy.1)⟩

/-- Away from the other trace, the closure of a component meets the
first trace in a relatively open set. -/
theorem exists_open_inter_trace_subset_closure_component (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {x z : CosetCover v a} (hx : z ∈ closure (connectedComponentIn Ω x))
    (inX : z ∈ X) (offY : z ∉ Y) :
    ∃ U : Set (CosetCover v a), IsOpen U ∧ z ∈ U ∧ U ∩ X ⊆ closure (connectedComponentIn Ω x) :=
  exists_open_inter_trace_subset_closure_component_of_locally_contained v a p q dim hx inX
    (isClosed_cutGeodesicTrace v a q).isOpen_compl offY (fun _ hy => (hy.1 hy.2).elim)

private theorem trace_in_closure_of_locally_contained
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (connected : IsPreconnected X)
    {x : CosetCover v a} (touches : (X ∩ closure (connectedComponentIn Ω x)).Nonempty)
    (near : ∀ z ∈ X, z ∈ closure (connectedComponentIn Ω x) →
      ∃ W : Set (CosetCover v a), IsOpen W ∧ z ∈ W ∧ W ∩ Y ⊆ X) :
    X ⊆ closure (connectedComponentIn Ω x) := by
  let C := connectedComponentIn Ω x
  let H : Set X := Subtype.val ⁻¹' closure C
  have closedH : IsClosed H := isClosed_closure.preimage continuous_subtype_val
  have openH : IsOpen H := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨W,openW,inW,contained⟩ := near z z.property hz
    obtain ⟨U,openU,inU,sub⟩ :=
      exists_open_inter_trace_subset_closure_component_of_locally_contained v a p q dim hz z.property
        openW inW contained
    have neighbourhood : (Subtype.val ⁻¹' U : Set X) ∈ 𝓝 z :=
      (openU.preimage continuous_subtype_val).mem_nhds inU
    exact Filter.mem_of_superset neighbourhood (fun y hy => sub ⟨hy,y.property⟩)
  let _ : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp connected
  obtain ⟨y,hy,hit⟩ := touches
  have all : H = univ := IsClopen.eq_univ ⟨closedH,openH⟩ ⟨⟨y,hy⟩,hit⟩
  exact fun z hz => Set.eq_univ_iff_forall.mp all ⟨z,hz⟩

private theorem trace_avoids_closure_if_intersection_avoids_closure
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (connected : IsPreconnected X)
    (crosses : (X ∩ Y).Nonempty) {x : CosetCover v a}
    (avoids : Disjoint (X ∩ Y) (closure (connectedComponentIn Ω x))) :
    Disjoint X (closure (connectedComponentIn Ω x)) := by
  apply Set.disjoint_left.mpr
  intro y hy hit
  have all := trace_in_closure_of_locally_contained v a p q dim connected ⟨y,hy,hit⟩
    (fun z hz hclose => ⟨Yᶜ,(isClosed_cutGeodesicTrace v a q).isOpen_compl,
      fun h => Set.disjoint_left.mp avoids ⟨hz,h⟩ hclose,fun _ h => (h.1 h.2).elim⟩)
  obtain ⟨z,atX,atY⟩ := crosses
  exact Set.disjoint_left.mp avoids ⟨atX,atY⟩ (all atX)

/-- If the traces are connected and meet, the closure of every component
of their complement meets their common intersection. -/
theorem closure_component_meets_trace_intersection [PreconnectedSpace (CosetCover v a)]
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (connectedX : IsPreconnected X) (connectedY : IsPreconnected Y)
    (crosses : (X ∩ Y).Nonempty) {x : CosetCover v a} (hx : x ∈ Ω) :
    (closure (connectedComponentIn Ω x) ∩ (X ∩ Y)).Nonempty := by
  let C := connectedComponentIn Ω x
  by_contra no
  have avoids : Disjoint (X ∩ Y) (closure C) :=
    Set.disjoint_left.mpr fun _ hxy hz => no ⟨_,hz,hxy⟩
  have avoidsX := trace_avoids_closure_if_intersection_avoids_closure v a p q dim connectedX crosses avoids
  have reversed : Disjoint (Y ∩ X) (closure (connectedComponentIn (Y ∪ X)ᶜ x)) := by
    simpa only [inter_comm Y X,union_comm Y X] using avoids
  have avoidsY := trace_avoids_closure_if_intersection_avoids_closure v a q p dim connectedY
    (by simpa only [inter_comm Y X] using crosses) reversed
  rw [union_comm Y X] at avoidsY
  have closeWithin : closure C ⊆ Ω := fun _ hz hit => hit.elim
    (fun inX => Set.disjoint_left.mp avoidsX inX hz) (fun inY => Set.disjoint_left.mp avoidsY inY hz)
  have xIn : x ∈ C := mem_connectedComponentIn hx
  have closedC : IsClosed C := closure_subset_iff_isClosed.mp
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure xIn) closeWithin)
  have openC : IsOpen C := isOpen_connectedComponentIn_cover v a dim
    ((isClosed_cutGeodesicTrace v a p).union (isClosed_cutGeodesicTrace v a q)).isOpen_compl x
  have allC : C = univ := IsClopen.eq_univ ⟨closedC,openC⟩ ⟨x,xIn⟩
  obtain ⟨z,inX,_⟩ := crosses
  exact connectedComponentIn_subset Ω x (Set.eq_univ_iff_forall.mp allC z) (Or.inl inX)

/-- A compact complementary closure touching a noncompact trace must
meet the second trace at a point of local noncontainment. -/
theorem compact_closure_component_meets_trace_where_not_locally_contained
    [PreconnectedSpace (CosetCover v a)] (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (connectedX : IsPreconnected X) (connectedY : IsPreconnected Y) (crosses : (X ∩ Y).Nonempty)
    (noncompactX : ¬ IsCompact X) {x : CosetCover v a} (hx : x ∈ Ω)
    (compact : IsCompact (closure (connectedComponentIn Ω x))) :
    ∃ z ∈ closure (connectedComponentIn Ω x) ∩ (X ∩ Y),
      ∀ W : Set (CosetCover v a), IsOpen W → z ∈ W → ¬ W ∩ Y ⊆ X := by
  classical
  by_contra failure
  obtain ⟨w,wClose,wX,_⟩ := closure_component_meets_trace_intersection v a p q dim connectedX connectedY crosses hx
  have contained := trace_in_closure_of_locally_contained v a p q dim connectedX ⟨w,wX,wClose⟩ (by
    intro z hz close
    by_cases hy : z ∈ Y
    · by_contra absent
      exact failure ⟨z,⟨close,hz,hy⟩,fun U openU inU within => absent ⟨U,openU,inU,within⟩⟩
    · exact ⟨Yᶜ,(isClosed_cutGeodesicTrace v a q).isOpen_compl,hy,fun _ h => (h.1 h.2).elim⟩)
  exact noncompactX (compact.of_isClosed_subset (isClosed_cutGeodesicTrace v a p) contained)

local notation "T" => cutNormalType v a B
local notation "P" => projectivePositions (fun e => cutCoordinate v a e (q e))

private theorem cutEdge_eq_of_active_ends_at_position (e d : CutEdge v a B)
    (left : activeVertex v a ((T).realizeVertex P d) e.val.1)
    (right : activeVertex v a ((T).realizeVertex P d) e.val.2) : e = d := by
  obtain ⟨first,last⟩ := cutEdgeEnds v a B d
  have leftVertex : (cutEdgeCell v a B d).HasVertex e.val.1 :=
    hasVertex_of_active_in_chart v a (by decide) left
  have rightVertex : (cutEdgeCell v a B d).HasVertex e.val.2 :=
    hasVertex_of_active_in_chart v a (by decide) right
  have leftEnd := LiftedCell.eq_end_of_hasVertex first last leftVertex d.property.1.1.ne
  have rightEnd := LiftedCell.eq_end_of_hasVertex first last rightVertex d.property.1.1.ne
  exact Subtype.ext (Prod.ext (leftEnd.resolve_right (fun h => d.property.2.2 (h ▸ e.property.2.1)))
    (rightEnd.resolve_left (fun h => e.property.2.2 (h.symm ▸ d.property.2.1))))

/-- Local noncontainment at a common edge point is witnessed by an arc
starting on that edge. -/
theorem exists_incident_arc_not_subset_of_not_locally_contained {e : CutEdge v a B}
    (inX : (T).realizeVertex P e ∈ X)
    (near : ∀ W : Set (CosetCover v a), IsOpen W → (T).realizeVertex P e ∈ W → ¬ W ∩ Y ⊆ X) :
    ∃ g : CutGerm v a B, g.vertex = e ∧ ¬ range ((T).realizeArc P g) ⊆ X := by
  classical
  by_contra none
  let U : Set (CosetCover v a) :=
    {y | activeVertex v a y e.val.1} ∩ {y | activeVertex v a y e.val.2}
  have openU : IsOpen U := (isOpen_activeVertex v a e.val.1).inter (isOpen_activeVertex v a e.val.2)
  obtain ⟨first,last⟩ := cutEdgeEnds v a B e
  have inU : (T).realizeVertex P e ∈ U := ⟨realizedVertex_active v a q first,realizedVertex_active v a q last⟩
  apply near U openU inU
  intro y hy
  have onY := hy.2
  rw [cutGeodesicTrace_eq_projective_trace] at onY
  rcases onY with ⟨d,rfl⟩ | ⟨g,t,_,arcEq⟩
  · have same := cutEdge_eq_of_active_ends_at_position v a q e d hy.1.1 hy.1.2
    rw [←same]
    exact inX
  · obtain ⟨s,hs⟩ := (T).realizeArc_mem_realization P g rfl t
    have eq : g.face.realization (by decide) s = y := hs.trans arcEq
    have atFirst : g.face.HasVertex e.val.1 :=
      hasVertex_of_active_in_chart v a (by decide) (eq.symm ▸ hy.1.1)
    have atLast : g.face.HasVertex e.val.2 :=
      hasVertex_of_active_in_chart v a (by decide) (eq.symm ▸ hy.1.2)
    have inc : (cutEdgeCell v a B e).Incidence g.face := (cutEdgeCell_incident_iff v a B).mpr
      ⟨⟨e.val.1.1,atFirst.member⟩,⟨e.val.2.1,atLast.member⟩,
        Prod.ext rfl atFirst.sheet,Prod.ext rfl atLast.sheet⟩
    let h : CutGerm v a B := ⟨(e,g.face),inc⟩
    have zero := (cutFaceLevel_eq_zero_iff v a q g.face s).mpr (eq.symm ▸ hy.2)
    have along : y ∈ range ((T).realizeArc P h) :=
      eq ▸ (cutFaceLevel_eq_zero_iff_mem_germ v a q ⟨h,rfl⟩ s).mp zero
    by_contra missed
    exact none ⟨h,rfl,fun within => missed (within along)⟩

variable {A₁ B₁ : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A₁ → EdgePosition) (pB : CutEdge v 1 B₁ → EdgePosition)

local notation "XA" => cutGeodesicTrace v 1 pA
local notation "XB" => cutGeodesicTrace v 1 pB

/-- Intersecting locally shortest traces with only transverse face
intersections have no complementary component with compact closure. -/
theorem LocallyShortestRegularCut.no_compact_complement_component_of_transverse_intersection
    [PreconnectedSpace (CosetCover v (1 : G))]
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (minA : LocallyShortestRegularCut v A₁ pA)
    (minB : LocallyShortestRegularCut v B₁ pB) (connectedA : IsPreconnected XA) (connectedB : IsPreconnected XB)
    (meet : (XA ∩ XB).Nonempty)
    (transverse : ∀ z ∈ XA ∩ XB, ∃ f : CoverCell v (1 : G) 3,
      cutFaceChordsCross v 1 pA pB f ∧
        ∀ i : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f i))
    {x : CosetCover v (1 : G)} (hx : x ∈ (XA ∪ XB)ᶜ) :
    ¬ IsCompact (closure (connectedComponentIn (XA ∪ XB)ᶜ x)) := by
  obtain ⟨z,close,hit⟩ := closure_component_meets_trace_intersection v 1 pA pB dim connectedA connectedB meet hx
  obtain ⟨f,cross,active⟩ := transverse z hit
  exact LocallyShortestRegularCut.no_compact_closure_at_transverse_face v pA pB dim minA minB cross active close

/-- The transverse comparison applies whenever no lifted edge has a
common placed endpoint of the two cuts. -/
theorem LocallyShortestRegularCut.no_compact_complement_component_of_no_shared_endpoint
    [PreconnectedSpace (CosetCover v (1 : G))]
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (minA : LocallyShortestRegularCut v A₁ pA)
    (minB : LocallyShortestRegularCut v B₁ pB) (connectedA : IsPreconnected XA) (connectedB : IsPreconnected XB)
    (meet : (XA ∩ XB).Nonempty)
    (noEndpoint : ∀ (e : CutEdge v 1 A₁) (f : CutEdge v 1 B₁), cutEdgeCell v 1 A₁ e = cutEdgeCell v 1 B₁ f →
      cutCoordinate v 1 e (pA e) ≠ cutCoordinate v 1 f (pB f))
    {x : CosetCover v (1 : G)} (hx : x ∈ (XA ∪ XB)ᶜ) :
    ¬ IsCompact (closure (connectedComponentIn (XA ∪ XB)ᶜ x)) := by
  refine LocallyShortestRegularCut.no_compact_complement_component_of_transverse_intersection
    v pA pB dim minA minB connectedA connectedB meet (fun z hit => ?_) hx
  rcases cutGeodesicTrace_transverse_or_shared_endpoint v 1 pA pB hit with transverse | ⟨e,f,cell,pos⟩
  · exact transverse
  · exact (noEndpoint e f cell pos).elim

/-- Two distinct common points in a lifted triangle make the two trace
arcs agree in that triangle. -/
theorem trace_subset_on_face_of_two_common_points (f : CoverCell v a 3)
    {y z : CosetCover v a}
    (yIn : y ∈ (X ∩ Y) ∩ range (f.realization (by decide)))
    (zIn : z ∈ (X ∩ Y) ∩ range (f.realization (by decide))) (different : y ≠ z) :
    Y ∩ range (f.realization (by decide)) ⊆ X := by
  rcases cutGeodesicTrace_inter_face_subsingleton_or_arc v a q p f with one | ⟨g,eq⟩
  · exact (different (one ⟨⟨yIn.1.2,yIn.1.1⟩,yIn.2⟩ ⟨⟨zIn.1.2,zIn.1.1⟩,zIn.2⟩)).elim
  · rintro w ⟨wY,s,rfl⟩
    have zero := (cutFaceLevel_eq_zero_iff v a q f s).mpr wY
    have hit := (cutFaceLevel_eq_zero_iff_mem_germ v a q g s).mp zero
    have both : f.realization (by decide) s ∈ (Y ∩ X) ∩ range (f.realization (by decide)) := by
      rwa [eq]
    exact both.1.2

/-- A compact complementary closure has a common placed edge vertex
where the second trace is not locally contained in the first. -/
theorem LocallyShortestRegularCut.compact_closure_component_meets_shared_endpoint_without_local_containment
    [PreconnectedSpace (CosetCover v (1 : G))] (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A₁ pA) (minB : LocallyShortestRegularCut v B₁ pB)
    (connectedA : IsPreconnected XA) (connectedB : IsPreconnected XB) (meet : (XA ∩ XB).Nonempty)
    (noncompactA : ¬ IsCompact XA) {x : CosetCover v (1 : G)} (hx : x ∈ (XA ∪ XB)ᶜ)
    (compact : IsCompact (closure (connectedComponentIn (XA ∪ XB)ᶜ x))) :
    ∃ z ∈ closure (connectedComponentIn (XA ∪ XB)ᶜ x),
      ∃ (eA : CutEdge v 1 A₁) (eB : CutEdge v 1 B₁),
        (cutNormalType v 1 A₁).realizeVertex (projectivePositions (fun e => cutCoordinate v 1 e (pA e))) eA = z ∧
          (cutNormalType v 1 B₁).realizeVertex (projectivePositions (fun e => cutCoordinate v 1 e (pB e))) eB = z ∧
      ∃ g : CutGerm v 1 B₁, g.vertex = eB ∧
        ¬ range ((cutNormalType v 1 B₁).realizeArc
          (projectivePositions (fun e => cutCoordinate v 1 e (pB e))) g) ⊆ XA := by
  obtain ⟨z,⟨close,hit⟩,near⟩ := compact_closure_component_meets_trace_where_not_locally_contained
    v 1 pA pB dim connectedA connectedB meet noncompactA hx compact
  rcases cutGeodesicTrace_inter_at_vertex_or_face v 1 pA pB hit with ⟨eA,eB,left,right⟩ | ⟨f,active,cross | two⟩
  · exact ⟨z,close,eA,eB,left,right,exists_incident_arc_not_subset_of_not_locally_contained
      v 1 pA pB (right.symm ▸ hit.1) (right.symm ▸ near)⟩
  · exact (LocallyShortestRegularCut.no_compact_closure_at_transverse_face v pA pB dim
      minA minB cross active close compact).elim
  · obtain ⟨y,yIn,different⟩ := two
    let U : Set (CosetCover v (1 : G)) :=
      ⋂ i : f.base.val, {w | activeVertex v 1 w (liftedCellVertex v 1 f i)}
    have inFace : U ⊆ range (f.realization (by decide)) :=
      fun _ h => mem_face_of_all_vertices_active v 1 dim (mem_iInter.mp h)
    have zIn : z ∈ U := mem_iInter.mpr active
    have openU : IsOpen U :=
      isOpen_iInter_of_finite (fun i : f.base.val => isOpen_activeVertex v 1 (liftedCellVertex v 1 f i))
    have contained := trace_subset_on_face_of_two_common_points v 1 pA pB f yIn ⟨hit,inFace zIn⟩ different
    exact (near U openU zIn (fun _ h => contained ⟨h.2,inFace h.1⟩)).elim

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.closure_component_meets_trace_intersection
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.compact_closure_component_meets_trace_where_not_locally_contained
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_incident_arc_not_subset_of_not_locally_contained
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_complement_component_of_transverse_intersection
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_complement_component_of_no_shared_endpoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.compact_closure_component_meets_shared_endpoint_without_local_containment
