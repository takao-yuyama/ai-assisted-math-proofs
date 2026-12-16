import WellNestedWordProblem.AnnulusSplitting.GeodesicSides
import WellNestedWordProblem.AnnulusSplitting.ChartSegments
import WNGraphMidpointComponentCut

/-! Within a chart each side joins to a vertex of the corresponding
colour. Paths in the induced vertex graph then give precisely the
geometric components of the complement. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicSideComponents {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a S → EdgePosition)

def cutVertexSide (S : Set (V × Geometry.Schreier.Vertex a)) (inside : Bool) : Set (V × Geometry.Schreier.Vertex a) :=
  if inside then S else Sᶜ

private abbrev liftVertex (x : V × Geometry.Schreier.Vertex a) : CosetCover v a :=
  (fiberAtVertex v a x.1 x.2).val

theorem vertex_mem_cutGeodesicSide_iff (inside : Bool) (x : V × Geometry.Schreier.Vertex a) :
    liftVertex v a x ∈ cutGeodesicSide v a p inside ↔ x ∈ cutVertexSide a S inside := by
  classical
  change (CutChart.vertex x).realize () ∈ cutGeodesicSide v a p inside ↔ _
  rw [realize_mem_cutGeodesicSide_iff v a p inside (.vertex x) ()]
  cases inside <;> by_cases hx : x ∈ S <;> norm_num [onCutSide,CutChart.level,cutVertexSide,hx]

theorem onCutSide_interpolate (inside : Bool) {x y : ℝ} (hx : onCutSide inside x)
    (hy : onCutSide inside y) (t : unitInterval) : onCutSide inside ((1 - (t : ℝ)) * x + (t : ℝ) * y) := by
  cases inside
  · exact convex_Iio (0 : ℝ) hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  · exact convex_Ioi (0 : ℝ) hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem joinedIn_cutGeodesicSide_of_chart (inside : Bool) (c : CutChart v a) (q r : c.Param)
    (hq : onCutSide inside (c.level p q)) (hr : onCutSide inside (c.level p r)) :
    JoinedIn (cutGeodesicSide v a p inside) (c.realize q) (c.realize r) := by
  refine ⟨(c.parameterPath q r).map c.realize.continuous,fun t => ?_⟩
  apply (realize_mem_cutGeodesicSide_iff v a p inside c (c.parameterPath q r t)).mpr
  rw [c.parameterPath_level]
  exact onCutSide_interpolate inside hq hr t

private theorem exists_face_vertex_onSide (inside : Bool) {f : CoverCell v a 3} {q : simplex f.base.val}
    (side : onCutSide inside (cutFaceLevel v a p f q)) :
    ∃ i : f.base.val, liftedCellVertex v a f i ∈ cutVertexSide a S inside := by
  classical
  by_cases crossed : Nonempty ((cutNormalType v a S).faceGerms f)
  · obtain ⟨g⟩ := crossed
    have face : g.val.face = f := g.property
    have inc := g.val.property
    change (cutEdgeCell v a S g.val.vertex).Incidence g.val.face at inc
    rw [face] at inc
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v a S).mp inc
    cases inside
    · exact ⟨j,fun h => g.val.vertex.property.2.2 (hj ▸ h)⟩
    · exact ⟨i,hi.symm ▸ g.val.vertex.property.2.1⟩
  · rw [cutFaceLevel,dite_eq_right crossed] at side
    by_cases all : ∀ i : f.base.val, liftedCellVertex v a f i ∈ S
    · rw [ite_eq_left all] at side
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (f.base.property.2.symm ▸ (by decide : 0 < 3))
      cases inside
      · norm_num [onCutSide] at side
      · exact ⟨⟨i,hi⟩,all ⟨i,hi⟩⟩
    · rw [ite_eq_right all] at side
      cases inside
      · exact not_forall.mp all
      · norm_num [onCutSide] at side

/-- If a chart realizes a point of the indicated side, the chart has
a vertex on that side. -/
theorem CutChart.exists_vertex_of_onCutSide (inside : Bool) (c : CutChart v a) (t : c.Param)
    (sign : onCutSide inside (c.level p t)) :
    ∃ x, c.HasVertex x ∧ x ∈ cutVertexSide a S inside := by
  classical
  cases c with
  | vertex x =>
    exact ⟨x, rfl, (vertex_mem_cutGeodesicSide_iff v a p inside x).mp
      ((realize_mem_cutGeodesicSide_iff v a p inside (.vertex x) t).mpr sign)⟩
  | @edge x y adj =>
    by_contra! none
    have hx := none x (Or.inl rfl)
    have hy := none y (Or.inr rfl)
    change onCutSide inside (cutGraphEdgeLevel v a p adj t) at sign
    cases inside
    · have left : x ∈ S := Classical.not_not.mp hx
      have right : y ∈ S := Classical.not_not.mp hy
      norm_num [onCutSide, cutGraphEdgeLevel, left, right] at sign
    · norm_num [onCutSide, cutGraphEdgeLevel, show x ∉ S from hx, show y ∉ S from hy] at sign
  | face f =>
    obtain ⟨i, hi⟩ := exists_face_vertex_onSide v a p inside sign
    exact ⟨liftedCellVertex v a f i, ⟨i.property, rfl⟩, hi⟩

/-- Starting at a point on one side, a straight path in a closed chart
reaches a vertex of the same colour while staying on that side. -/
theorem exists_joinedIn_cutGeodesicSide_vertex (inside : Bool) {z : CosetCover v a}
    (hz : z ∈ cutGeodesicSide v a p inside) :
    ∃ x ∈ cutVertexSide a S inside, JoinedIn (cutGeodesicSide v a p inside) z (liftVertex v a x) := by
  obtain ⟨c,q,good,rfl⟩ := hz
  cases c with
  | vertex x =>
    have member := (realize_mem_cutGeodesicSide_iff v a p inside (.vertex x) q).mpr good
    exact ⟨x,(vertex_mem_cutGeodesicSide_iff v a p inside x).mp member,JoinedIn.refl member⟩
  | @edge x y adj =>
    change unitInterval at q
    have chartEndpoints : x ∈ cutVertexSide a S inside ∨ y ∈ cutVertexSide a S inside := by
      classical
      by_contra! none
      change onCutSide inside (cutGraphEdgeLevel v a p adj q) at good
      cases inside
      · have hu : x ∈ S := by by_contra out; exact none.1 out
        have hw : y ∈ S := by by_contra out; exact none.2 out
        norm_num [cutGraphEdgeLevel,onCutSide,hu,hw] at good
      · have hu : x ∉ S := none.1
        have hw : y ∉ S := none.2
        norm_num [cutGraphEdgeLevel,onCutSide,hu,hw] at good
    rcases chartEndpoints with hx | hy
    · have start : (CutChart.edge adj).realize (0 : unitInterval) = liftVertex v a x := (liftedGraphEdgePath v a adj).source
      have atStart := (vertex_mem_cutGeodesicSide_iff v a p inside x).mpr hx
      have sign := (realize_mem_cutGeodesicSide_iff v a p inside (.edge adj) (0 : unitInterval)).mp (start.symm ▸ atStart)
      exact ⟨x,hx,start ▸ joinedIn_cutGeodesicSide_of_chart v a p inside (.edge adj) q (0 : unitInterval) good sign⟩
    · have finish : (CutChart.edge adj).realize (1 : unitInterval) = liftVertex v a y := (liftedGraphEdgePath v a adj).target
      have atFinish := (vertex_mem_cutGeodesicSide_iff v a p inside y).mpr hy
      have sign := (realize_mem_cutGeodesicSide_iff v a p inside (.edge adj) (1 : unitInterval)).mp (finish.symm ▸ atFinish)
      exact ⟨y,hy,finish ▸ joinedIn_cutGeodesicSide_of_chart v a p inside (.edge adj) q (1 : unitInterval) good sign⟩
  | face f =>
    obtain ⟨i,hi⟩ := exists_face_vertex_onSide v a p inside good
    let r := faceVertex (K := K) i.property
    let x := liftedCellVertex v a f i
    have endpoint : (CutChart.face f).realize r = liftVertex v a x := f.realization_vertexFiber (by decide) i
    have member := (vertex_mem_cutGeodesicSide_iff v a p inside x).mpr hi
    have sign := (realize_mem_cutGeodesicSide_iff v a p inside (.face f) r).mp (endpoint.symm ▸ member)
    exact ⟨x,hi,endpoint ▸ joinedIn_cutGeodesicSide_of_chart v a p inside (.face f) q r good sign⟩

private theorem joinedIn_cutGeodesicSide_of_walk (inside : Bool) {x y : cutVertexSide a S inside}
    (walk : ((liftedGraph v a).induce (cutVertexSide a S inside)).Walk x y) :
    JoinedIn (cutGeodesicSide v a p inside) (liftVertex v a x.val) (liftVertex v a y.val) := by
  induction walk with
  | @nil u => exact JoinedIn.refl ((vertex_mem_cutGeodesicSide_iff v a p inside _).mpr u.property)
  | @cons u w y edge _ ih =>
    have adj : (liftedGraph v a).Adj u.val w.val := edge
    have one : JoinedIn (cutGeodesicSide v a p inside) (liftVertex v a u.val) (liftVertex v a w.val) := by
      refine ⟨liftedGraphEdgePath v a adj,fun t => ?_⟩
      apply (realize_mem_cutGeodesicSide_iff v a p inside (.edge adj) t).mpr
      have hu := u.property
      have hw := w.property
      change onCutSide inside (cutGraphEdgeLevel v a p adj t)
      classical
      cases inside
      · have fromU : u.val ∉ S := hu
        have fromW : w.val ∉ S := hw
        norm_num [onCutSide,cutGraphEdgeLevel,fromU,fromW]
      · have fromU : u.val ∈ S := hu
        have fromW : w.val ∈ S := hw
        norm_num [onCutSide,cutGraphEdgeLevel,fromU,fromW]
    exact one.trans ih

theorem isPathConnected_cutGeodesicSide (inside : Bool) (nonempty : (cutVertexSide a S inside).Nonempty)
    (connected : ((liftedGraph v a).induce (cutVertexSide a S inside)).Preconnected) :
    IsPathConnected (cutGeodesicSide v a p inside) := by
  obtain ⟨x,hx⟩ := nonempty
  refine ⟨liftVertex v a x,(vertex_mem_cutGeodesicSide_iff v a p inside x).mpr hx,?_⟩
  intro y hy
  obtain ⟨z,hz,path⟩ := exists_joinedIn_cutGeodesicSide_vertex v a p inside hy
  obtain ⟨walk⟩ := connected ⟨x,hx⟩ ⟨z,hz⟩
  exact (joinedIn_cutGeodesicSide_of_walk v a p inside walk).trans path.symm

/-- A connected vertex shore gives the entire connected component of
every geometric point on its side of the positioned trace. -/
theorem connectedComponentIn_compl_cutGeodesicTrace (dim : ∀ F ∈ K.faces, F.card ≤ 3) (inside : Bool)
    (connected : ((liftedGraph v a).induce (cutVertexSide a S inside)).Preconnected)
    {z : CosetCover v a} (hz : z ∈ cutGeodesicSide v a p inside) :
    connectedComponentIn (cutGeodesicTrace v a p)ᶜ z = cutGeodesicSide v a p inside := by
  have existsVertex : (cutVertexSide a S inside).Nonempty := by
    obtain ⟨x,hx,_⟩ := exists_joinedIn_cutGeodesicSide_vertex v a p inside hz
    exact ⟨x,hx⟩
  have both (b : Bool) : IsOpen (cutGeodesicSide v a p b) := isOpen_cutGeodesicSide v a p dim b
  have cover := compl_cutGeodesicTrace_eq_sides v a p dim
  have disj := disjoint_cutGeodesicSides v a p
  have memRange := cutGeodesicSide_subset_compl v a p inside hz
  have memComp := mem_connectedComponentIn memRange
  have anyIn := connectedComponentIn_subset (cutGeodesicTrace v a p)ᶜ z
  have sub : connectedComponentIn (cutGeodesicTrace v a p)ᶜ z ⊆
      cutGeodesicSide v a p true ∪ cutGeodesicSide v a p false := by rw [← cover]; exact anyIn
  have apart : connectedComponentIn (cutGeodesicTrace v a p)ᶜ z ∩
      (cutGeodesicSide v a p true ∩ cutGeodesicSide v a p false) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp disj,inter_empty]
  have subset := (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn)
    _ _ (both true) (both false) sub apart
  have one : connectedComponentIn (cutGeodesicTrace v a p)ᶜ z ⊆ cutGeodesicSide v a p inside := by
    cases inside
    · exact subset.resolve_left (fun wrong => Set.disjoint_left.mp disj (wrong memComp) hz)
    · exact subset.resolve_right (fun wrong => Set.disjoint_left.mp disj hz (wrong memComp))
  have preconnected := (isPathConnected_cutGeodesicSide v a p inside existsVertex connected).isConnected.2
  exact one.antisymm (preconnected.subset_connectedComponentIn hz (cutGeodesicSide_subset_compl v a p inside))

/-- When both induced vertex shores are connected and nonempty, a
representative from each gives the two distinct connected components. -/
theorem cutGeodesicTrace_complement_two_components (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (inside : ((liftedGraph v a).induce S).Preconnected) (outside : ((liftedGraph v a).induce Sᶜ).Preconnected)
    {x y : V × Geometry.Schreier.Vertex a} (hx : x ∈ S) (hy : y ∉ S) :
    let A := connectedComponentIn (cutGeodesicTrace v a p)ᶜ (liftVertex v a x)
    let B := connectedComponentIn (cutGeodesicTrace v a p)ᶜ (liftVertex v a y)
    A = cutGeodesicSide v a p true ∧ B = cutGeodesicSide v a p false ∧
      Disjoint A B ∧ (cutGeodesicTrace v a p)ᶜ = A ∪ B := by
  have A := connectedComponentIn_compl_cutGeodesicTrace v a p dim true inside
    ((vertex_mem_cutGeodesicSide_iff v a p true x).mpr hx)
  have B := connectedComponentIn_compl_cutGeodesicTrace v a p dim false outside
    ((vertex_mem_cutGeodesicSide_iff v a p false y).mpr hy)
  exact ⟨A,B,by rw [A,B]; exact disjoint_cutGeodesicSides v a p,
    by rw [A,B]; exact compl_cutGeodesicTrace_eq_sides v a p dim⟩

/-- If the lifted midpoint graph is connected, both vertex shores of
the regular lift are connected. They give the same two components for
any geodesic placement of that lifted cut. -/
theorem regularCutGeodesicTrace_complement_two_components (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (joined : (regularMidpointGraph v a S).Preconnected) (C : (regularMidpointGraph v a S).ConnectedComponent)
    (q : RegularCutEdge v a S → EdgePosition) :
    let U := regularCutSide v a S
    ∃ (x y : V × Geometry.Schreier.Vertex (1 : G)), x ∈ U ∧ y ∉ U ∧
      connectedComponentIn (cutGeodesicTrace v 1 q)ᶜ (liftVertex v 1 x) = cutGeodesicSide v 1 q true ∧
      connectedComponentIn (cutGeodesicTrace v 1 q)ᶜ (liftVertex v 1 y) = cutGeodesicSide v 1 q false ∧
      Disjoint (cutGeodesicSide v 1 q true) (cutGeodesicSide v 1 q false) ∧
      (cutGeodesicTrace v 1 q)ᶜ = cutGeodesicSide v 1 q true ∪ cutGeodesicSide v 1 q false := by
  have boundary := crossingEdges_eq_of_preconnected joined C
  obtain ⟨inside,outside⟩ := preconnected_sides_of_component_crossingEdges connected C boundary
  obtain ⟨e,_⟩ := C.nonempty_supp
  exact ⟨e.val.1,e.val.2,e.property.2.1,e.property.2.2,
    connectedComponentIn_compl_cutGeodesicTrace v 1 q dim true inside
      ((vertex_mem_cutGeodesicSide_iff v 1 q true e.val.1).mpr e.property.2.1),
    connectedComponentIn_compl_cutGeodesicTrace v 1 q dim false outside
      ((vertex_mem_cutGeodesicSide_iff v 1 q false e.val.2).mpr e.property.2.2),
    disjoint_cutGeodesicSides v 1 q,compl_cutGeodesicTrace_eq_sides v 1 q dim⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_complement_two_components
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regularCutGeodesicTrace_complement_two_components
