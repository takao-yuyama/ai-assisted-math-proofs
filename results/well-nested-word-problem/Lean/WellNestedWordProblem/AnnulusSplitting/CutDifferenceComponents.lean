import WellNestedWordProblem.AnnulusSplitting.CutDifferenceCompact
import WellNestedWordProblem.AnnulusSplitting.PositionedCutEdge

/-! Realize the difference incidence graph in the complement of the two
geodesic traces. A walk in the graph stays within one component of that
complement. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WNExternal.OpenAI.Polyhedron WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutDifferenceComponents {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "Face" => CoverCell v (1 : G) 3
local notation "H" => cutDifferenceGraph v pA pB
local notation "Ω" => (cutGeodesicTrace v 1 pA ∪ cutGeodesicTrace v 1 pB)ᶜ

private abbrev liftedVertexPoint (x : Vertex) : CosetCover v (1 : G) :=
  (fiberAtVertex v (1 : G) x.1 x.2).val

/-- The part of a closed triangle inside the first cut and outside the
second, with both traces removed. -/
def cutDifferenceInTriangle (f : Face) : Set (CosetCover v (1 : G)) :=
  {z | ∃ x : simplex f.base.val,
    0 < cutFaceLevel v 1 pA f x ∧ cutFaceLevel v 1 pB f x < 0 ∧ f.realization (by decide) x = z}

private def cutDifferenceInEdge (e : CutEdge v 1 A) (span : spansCutDifference v pA pB e) :
    Set (CosetCover v (1 : G)) :=
  {z | ∃ t : unitInterval,
    sideParameter (pB span.choose).val < (t : ℝ) ∧ (t : ℝ) < sideParameter (pA e).val ∧
      liftedEdgePoint v 1 e.property.1 t = z}

/-- The subset of a cell represented by a vertex of the incidence graph. -/
def CutDifferenceCell.points : CutDifferenceCell v pA pB → Set (CosetCover v (1 : G))
  | .vertex x _ => {liftedVertexPoint v x}
  | .edge e span => cutDifferenceInEdge v pA pB e span
  | .triangle f => cutDifferenceInTriangle v pA pB f

theorem cutDifferenceInTriangle_subset_complement {f : Face} :
    cutDifferenceInTriangle v pA pB f ⊆ Ω := by
  rintro _ ⟨q,ha,hb,rfl⟩
  exact fun hit => hit.elim
    (fun inA => ha.ne' ((cutFaceLevel_eq_zero_iff v 1 pA f q).mpr inA))
    (fun inB => hb.ne ((cutFaceLevel_eq_zero_iff v 1 pB f q).mpr inB))

private theorem liftedVertexPoint_mem_complement (x : Vertex) : liftedVertexPoint v x ∈ Ω := by
  simp only [mem_compl_iff,mem_union,not_or,cutGeodesicTrace_eq_projective_trace]
  exact ⟨(cutNormalType v 1 A).vertexFiber_not_mem_trace _ x.1 x.2,
    (cutNormalType v 1 B).vertexFiber_not_mem_trace _ x.1 x.2⟩

private theorem cutDifferenceInEdge_subset (e : CutEdge v 1 A) (span : spansCutDifference v pA pB e) :
    cutDifferenceInEdge v pA pB e span ⊆ Ω := by
  let d := span.choose
  have same : e.val = d.val := span.choose_spec.1
  rintro _ ⟨t,below,above,rfl⟩
  have toSecond := liftedEdgePoint_congr v 1 e.property.1 d.property.1 same t
  simp only [mem_compl_iff,mem_union,not_or]
  refine ⟨?_,?_⟩
  · rw [liftedEdgePoint_mem_cutGeodesicTrace_iff]
    exact above.ne
  · rw [toSecond,liftedEdgePoint_mem_cutGeodesicTrace_iff]
    exact below.ne'

private theorem cellPoints_mem_complement (c : CutDifferenceCell v pA pB) : c.points v pA pB ⊆ Ω := by
  cases c with
  | vertex x hx =>
    intro z hz
    have same : z = liftedVertexPoint v x := hz
    exact same.symm ▸ liftedVertexPoint_mem_complement v pA pB x
  | edge e span => exact cutDifferenceInEdge_subset v pA pB e span
  | triangle f => exact cutDifferenceInTriangle_subset_complement v pA pB

theorem CutDifferenceCell.points_subset_carrier (c : CutDifferenceCell v pA pB) :
    c.points v pA pB ⊆ c.carrier v pA pB := by
  cases c with
  | vertex x hx => exact fun _ hz => hz
  | edge e span =>
    rintro _ ⟨t,_,_,rfl⟩
    exact liftedEdgePoint_mem_realization v 1 e.property.1 t
  | triangle f =>
    rintro _ ⟨q,_,_,rfl⟩
    exact ⟨q,rfl⟩

private theorem vertexPoint_mem_triangle {x : Vertex} (hx : x ∈ A \ B)
    {f : Face} (member : f.HasVertex x) : liftedVertexPoint v x ∈ cutDifferenceInTriangle v pA pB f := by
  let i : f.base.val := ⟨x.1,member.member⟩
  have eq : liftedCellVertex v 1 f i = x := Prod.ext rfl member.sheet
  refine ⟨faceVertex (K := K) i.property,(cutFaceLevel_vertex v 1 pA f i).1.mpr (eq.symm ▸ hx.1),
    (cutFaceLevel_vertex v 1 pB f i).2.mpr (eq.symm ▸ hx.2),?_⟩
  exact (f.realization_vertexFiber (by decide) i).trans
    (congrArg (fun sheet => (v.vertexFiber x.1 sheet).val) member.sheet)

private theorem edgePoints_subset_triangle (e : CutEdge v 1 A) (span : spansCutDifference v pA pB e)
    {f : Face} (inc : (cutEdgeCell v 1 A e).Incidence f) :
    cutDifferenceInEdge v pA pB e span ⊆ cutDifferenceInTriangle v pA pB f := by
  let d := span.choose
  have same : e.val = d.val := span.choose_spec.1
  have incB : (cutEdgeCell v 1 B d).Incidence f := cutEdgeCell_congr v 1 e d same ▸ inc
  obtain ⟨i,j,first,last⟩ := (cutEdgeCell_incident_iff v 1 A).mp inc
  have firstB : liftedCellVertex v 1 f i = d.val.1 := first.trans (congrArg Prod.fst same)
  have lastB : liftedCellVertex v 1 f j = d.val.2 := last.trans (congrArg Prod.snd same)
  rintro _ ⟨t,below,above,rfl⟩
  exact ⟨simplexPath (faceVertex (K := K) i.property) (faceVertex (K := K) j.property) t,
    (cutFaceLevel_on_cutEdge v 1 pA inc first last t).1.mpr above,
    (cutFaceLevel_on_cutEdge v 1 pB incB firstB lastB t).2.mpr below,
    (liftedEdgePoint_eq_face_path v 1 e.property.1 inc first last t).symm⟩

private theorem cutDifferenceInEdge_nonempty (e : CutEdge v 1 A) (span : spansCutDifference v pA pB e) :
    (cutDifferenceInEdge v pA pB e span).Nonempty := by
  let lower := sideParameter (pB span.choose).val
  let upper := sideParameter (pA e).val
  have order : lower < upper :=
    sideParameter_strictMonoOn (pB span.choose).property (pA e).property span.choose_spec.2
  have pos : 0 < lower := (sideParameter_mem (pB span.choose).property).1
  have bound : upper < 1 := (sideParameter_mem (pA e).property).2
  let t : unitInterval := ⟨(lower + upper) / 2,by linarith,by linarith⟩
  exact ⟨liftedEdgePoint v 1 e.property.1 t,t,by change lower < (lower + upper) / 2; linarith,
    by change (lower + upper) / 2 < upper; linarith,rfl⟩

theorem joinedIn_complement_of_triangleDifference {f : Face} {x y : CosetCover v (1 : G)}
    (hx : x ∈ cutDifferenceInTriangle v pA pB f) (hy : y ∈ cutDifferenceInTriangle v pA pB f) :
    JoinedIn Ω x y := by
  obtain ⟨u,huA,huB,rfl⟩ := hx
  obtain ⟨w,hwA,hwB,rfl⟩ := hy
  refine ⟨(simplexPath u w).map (f.realization (by decide)).continuous,fun t => ?_⟩
  apply cutDifferenceInTriangle_subset_complement v pA pB (f := f)
  refine ⟨simplexPath u w t,?_,?_,rfl⟩
  · rw [cutFaceLevel_simplexPath]
    exact convex_Ioi (0 : ℝ) huA hwA (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  · rw [cutFaceLevel_simplexPath]
    exact convex_Iio (0 : ℝ) huB hwB (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

private theorem joinedTo_neighbour {c d : CutDifferenceCell v pA pB} (adj : (H).Adj c d)
    {x : CosetCover v (1 : G)} (hx : x ∈ c.points v pA pB) :
    ∃ y ∈ d.points v pA pB, JoinedIn Ω x y := by
  cases c <;> cases d <;> try contradiction
  case vertex.vertex u hu w hw =>
    have eq : x = liftedVertexPoint v u := hx
    subst x
    have edge : (liftedGraph v (1 : G)).Adj u w := adj
    refine ⟨liftedVertexPoint v w,rfl,⟨liftedGraphEdgePath v 1 edge,fun t => ?_⟩⟩
    change liftedEdgePoint v 1 edge t ∈ Ω
    simp only [mem_compl_iff,mem_union,not_or]
    exact ⟨liftedEdgePoint_not_mem_cutGeodesicTrace v 1 pA edge ⟨fun _ => hw.1,fun _ => hu.1⟩ t,
      liftedEdgePoint_not_mem_cutGeodesicTrace v 1 pB edge ⟨fun h => (hu.2 h).elim,fun h => (hw.2 h).elim⟩ t⟩
  case vertex.triangle u hu f =>
    have eq : x = liftedVertexPoint v u := hx
    subst x
    have member : f.HasVertex u := adj
    exact ⟨liftedVertexPoint v u,vertexPoint_mem_triangle v pA pB hu member,
      JoinedIn.refl (liftedVertexPoint_mem_complement v pA pB u)⟩
  case edge.triangle e span f =>
    have inc : (cutEdgeCell v 1 A e).Incidence f := adj
    exact ⟨x,edgePoints_subset_triangle v pA pB e span inc hx,
      JoinedIn.refl (cutDifferenceInEdge_subset v pA pB e span hx)⟩
  case triangle.vertex f u hu =>
    have member : f.HasVertex u := adj
    exact ⟨liftedVertexPoint v u,rfl,
      joinedIn_complement_of_triangleDifference v pA pB hx (vertexPoint_mem_triangle v pA pB hu member)⟩
  case triangle.edge f e span =>
    have inc : (cutEdgeCell v 1 A e).Incidence f := adj
    obtain ⟨y,hy⟩ := cutDifferenceInEdge_nonempty v pA pB e span
    exact ⟨y,hy,joinedIn_complement_of_triangleDifference v pA pB hx
      (edgePoints_subset_triangle v pA pB e span inc hy)⟩

theorem CutDifferenceCell.joinedTo_reachable {c d : CutDifferenceCell v pA pB} (reach : (H).Reachable c d)
    {x : CosetCover v (1 : G)} (hx : x ∈ c.points v pA pB) :
    ∃ y ∈ d.points v pA pB, JoinedIn Ω x y := by
  obtain ⟨walk⟩ := reach
  induction walk generalizing x with
  | nil => exact ⟨x,hx,JoinedIn.refl (cellPoints_mem_complement v pA pB _ hx)⟩
  | cons adj rest ih =>
    obtain ⟨z,hz,join⟩ := joinedTo_neighbour v pA pB adj hx
    obtain ⟨y,hy,finish⟩ := ih hz
    exact ⟨y,hy,join.trans finish⟩

/-- The geometric component of a point in any cell of an infinite
difference component has noncompact closure. -/
theorem no_compact_difference_component_closure_of_point {c : CutDifferenceCell v pA pB}
    (infinite : ((H).connectedComponentMk c).supp.Infinite) {x : CosetCover v (1 : G)}
    (hx : x ∈ c.points v pA pB) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  intro compact
  have inside : x ∈ Ω := cellPoints_mem_complement v pA pB c hx
  have component : pathComponentIn Ω x ⊆ connectedComponentIn Ω x :=
    (isPathConnected_pathComponentIn inside).isConnected.2.subset_connectedComponentIn
      (mem_pathComponentIn_self inside) pathComponentIn_subset
  apply no_compact_set_intersects_infinite_difference_carriers v pA pB infinite compact
  intro d hd
  have same : (H).connectedComponentMk d = (H).connectedComponentMk c := hd
  have reach : (H).Reachable c d := SimpleGraph.ConnectedComponent.eq.mp same.symm
  obtain ⟨y,hy,join⟩ := CutDifferenceCell.joinedTo_reachable v pA pB reach hx
  exact ⟨y,subset_closure (component join),d.points_subset_carrier v pA pB hy⟩

/-- The geometric component that contains the selected region of a
triangle with an infinite incidence component has noncompact closure. -/
theorem no_compact_difference_component_closure {f : Face}
    (infinite : ((H).connectedComponentMk (.triangle f)).supp.Infinite) {x : CosetCover v (1 : G)}
    (hx : x ∈ cutDifferenceInTriangle v pA pB f) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) :=
  no_compact_difference_component_closure_of_point v pA pB infinite hx

/-- A component of the complement that meets the selected region of a
transverse triangle for two locally shortest cuts has noncompact closure. -/
theorem LocallyShortestRegularCut.no_compact_crossing_component_closure
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {f : Face} (cross : cutFaceChordsCross v 1 pA pB f) {x : CosetCover v (1 : G)}
    (hx : x ∈ cutDifferenceInTriangle v pA pB f) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) :=
  no_compact_difference_component_closure v pA pB
    (LocallyShortestRegularCut.infinite_cutDifference_component v pA pB minA minB cross) hx

private theorem face_region_nonempty_of_adjacent {f : Face} {d : CutDifferenceCell v pA pB}
    (adj : (H).Adj (.triangle f) d) : (cutDifferenceInTriangle v pA pB f).Nonempty := by
  cases d with
  | vertex x hx => exact ⟨liftedVertexPoint v x,vertexPoint_mem_triangle v pA pB hx adj⟩
  | edge e span =>
    obtain ⟨x,hx⟩ := cutDifferenceInEdge_nonempty v pA pB e span
    exact ⟨x,edgePoints_subset_triangle v pA pB e span adj hx⟩
  | triangle _ => exact False.elim adj

/-- A triangle in an infinite incidence component has a neighbouring
cell and therefore has a point in the selected region. -/
theorem triangleDifference_nonempty_of_infinite_component {f : Face}
    (infinite : ((H).connectedComponentMk (.triangle f)).supp.Infinite) :
    (cutDifferenceInTriangle v pA pB f).Nonempty := by
  by_contra empty
  apply infinite
  apply (finite_singleton (.triangle f)).subset
  intro d hd
  have same : (H).connectedComponentMk d = (H).connectedComponentMk (.triangle f) := hd
  obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.eq.mp same.symm
  cases walk with
  | nil => rfl
  | cons adj _ => exact (empty (face_region_nonempty_of_adjacent v pA pB adj)).elim

theorem LocallyShortestRegularCut.crossing_triangle_region_nonempty
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {f : Face} (cross : cutFaceChordsCross v 1 pA pB f) : (cutDifferenceInTriangle v pA pB f).Nonempty :=
  triangleDifference_nonempty_of_infinite_component v pA pB
    (LocallyShortestRegularCut.infinite_cutDifference_component v pA pB minA minB cross)

theorem LocallyShortestRegularCut.exists_complement_component_of_crossing
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {f : Face} (cross : cutFaceChordsCross v 1 pA pB f) :
    ∃ x ∈ cutDifferenceInTriangle v pA pB f, ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  obtain ⟨x,hx⟩ := LocallyShortestRegularCut.crossing_triangle_region_nonempty v pA pB minA minB cross
  exact ⟨x,hx,LocallyShortestRegularCut.no_compact_crossing_component_closure v pA pB minA minB cross hx⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_crossing_component_closure
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.exists_complement_component_of_crossing
