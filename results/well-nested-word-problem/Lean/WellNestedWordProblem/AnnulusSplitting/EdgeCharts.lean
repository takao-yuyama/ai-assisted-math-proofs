import WellNestedWordProblem.AnnulusSplitting.TraceCells
import WellNestedWordProblem.AnnulusSplitting.CutTrackIntersection

/-! Compare the directed parameter of a graph edge with its simplicial
parametrization and with the affine paths in incident triangles. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

open Set WNExternal.OpenAI.Polyhedron

noncomputable section

variable {V G A : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable [TopologicalSpace A] [DiscreteTopology A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

theorem realization_eq_liftFace {k : ℕ} (f : LiftedCell v A k) (positive : 0 < k)
    (i : f.base.val) (x : simplex f.base.val) :
    f.realization positive x = v.liftFace f.base.property.1 i.property (f.sheet i) x := by
  obtain ⟨j,active⟩ := exists_positive K (f.realization positive x).1
  have member := mem_face_of_openStar active x.property
  have base : (f.realization positive x).1 = (v.liftFace f.base.property.1 i.property (f.sheet i) x).1 := rfl
  apply v.eq_of_base_and_sheet active base
  rw [f.sheetAt_realization positive x ⟨j,member⟩,
    v.sheetAt_liftFace f.base.property.1 i.property member]
  exact f.coherent i ⟨j,member⟩

theorem realization_vertexFiber {k : ℕ} (f : LiftedCell v A k) (positive : 0 < k) (i : f.base.val) :
    f.realization positive (faceVertex (K := K) i.property) = (v.vertexFiber i.val (f.sheet i)).val := by
  rw [f.realization_eq_liftFace positive i,v.liftFace_vertex,v.self,Voltage.rightAct_one]

end

end WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusEdgeCharts {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable {u w : V × Geometry.Schreier.Vertex a}

def graphEdgeParameter (edge : (liftedGraph v a).Adj u w) (t : unitInterval) :
    simplex (liftedGraphEdgeCell v a edge).base.val :=
  simplexPath (faceVertex (K := K) (liftedGraphEdgeCell_ends v a edge).1.member)
    (faceVertex (K := K) (liftedGraphEdgeCell_ends v a edge).2.member) t

theorem graphEdgeParameter_coord (edge : (liftedGraph v a).Adj u w) (t : unitInterval) (i : V) :
    (graphEdgeParameter v a edge t).val i =
      (1 - (t : ℝ)) * (vertex K u.1).val i + (t : ℝ) * (vertex K w.1).val i := by
  unfold graphEdgeParameter
  rw [simplexPath_val,AffineMap.lineMap_apply_module]
  rfl

theorem liftedEdgePoint_eq_realization (edge : (liftedGraph v a).Adj u w) (t : unitInterval) :
    (liftedGraphEdgeCell v a edge).realization (by decide) (graphEdgeParameter v a edge t) =
      liftedEdgePoint v a edge t := by
  let i : (liftedGraphEdgeCell v a edge).base.val :=
    ⟨u.1,(liftedGraphEdgeCell_ends v a edge).1.member⟩
  have sheet : (liftedGraphEdgeCell v a edge).sheet i = u.2 := (liftedGraphEdgeCell_ends v a edge).1.sheet
  rw [(liftedGraphEdgeCell v a edge).realization_eq_liftFace (by decide) i,sheet]
  rfl

/-- The affine path in a triangle between the ends of an incident edge
is the same lifted edge path, with its prescribed direction. -/
theorem liftedEdgePoint_eq_face_path (edge : (liftedGraph v a).Adj u w)
    {f : CoverCell v a 3} (inc : (liftedGraphEdgeCell v a edge).Incidence f) {i j : f.base.val}
    (first : liftedCellVertex v a f i = u) (last : liftedCellVertex v a f j = w) (t : unitInterval) :
    liftedEdgePoint v a edge t =
      f.realization (by decide) (simplexPath (faceVertex (K := K) i.property)
        (faceVertex (K := K) j.property) t) := by
  rw [← liftedEdgePoint_eq_realization v a edge t]
  apply LiftedCell.realization_incidence (by decide) (by decide) inc
  funext k
  rw [graphEdgeParameter_coord,simplexPath_val,AffineMap.lineMap_apply_module]
  change (1 - (t : ℝ)) * (vertex K u.1).val k + (t : ℝ) * (vertex K w.1).val k =
    (1 - (t : ℝ)) * (vertex K i.val).val k + (t : ℝ) * (vertex K j.val).val k
  have eqI : i.val = u.1 := congrArg Prod.fst first
  have eqJ : j.val = w.1 := congrArg Prod.fst last
  rw [eqI,eqJ]

theorem liftedEdgePoint_mem_realization (edge : (liftedGraph v a).Adj u w) (t : unitInterval) :
    liftedEdgePoint v a edge t ∈ range ((liftedGraphEdgeCell v a edge).realization (by decide)) :=
  ⟨graphEdgeParameter v a edge t,liftedEdgePoint_eq_realization v a edge t⟩

theorem liftedEdgePoint_injective (edge : (liftedGraph v a).Adj u w) :
    Function.Injective (liftedEdgePoint v a edge) := by
  intro t r eq
  rw [← liftedEdgePoint_eq_realization v a edge t,← liftedEdgePoint_eq_realization v a edge r] at eq
  have coord := congrArg (fun z : CosetCover v a => z.1.val w.1) eq
  change (graphEdgeParameter v a edge t).val w.1 = (graphEdgeParameter v a edge r).val w.1 at coord
  have vanish : (vertex K u.1).val w.1 = 0 := by simp [vertex,edge.1.1.symm]
  simp only [graphEdgeParameter_coord,vanish,vertex_coordinate_self,mul_zero,mul_one,zero_add] at coord
  exact Subtype.ext coord

theorem liftedEdgePoint_congr {x y : V × Geometry.Schreier.Vertex a}
    (edge : (liftedGraph v a).Adj u w) (other : (liftedGraph v a).Adj x y)
    (same : (u,w) = (x,y)) (t : unitInterval) :
    liftedEdgePoint v a edge t = liftedEdgePoint v a other t := by
  have first : u = x := congrArg Prod.fst same
  have last : w = y := congrArg Prod.snd same
  subst x y
  rfl

omit [Fintype V] in
theorem cutEdgeCell_congr {U : Set (V × Geometry.Schreier.Vertex a)} (e : CutEdge v a S) (d : CutEdge v a U)
    (same : e.val = d.val) : cutEdgeCell v a S e = cutEdgeCell v a U d := by
  have base : (cutEdgeCell v a S e).base = (cutEdgeCell v a U d).base :=
    Subtype.ext (by rw [cutEdgeCell_vertices,cutEdgeCell_vertices,same])
  have start := (cutEdgeEnds v a S e).1
  have finish : (cutEdgeCell v a U d).HasVertex e.val.1 := same.symm ▸ (cutEdgeEnds v a U d).1
  exact LiftedCell.eq_of_base_and_sheet base start.member finish.member (start.sheet.trans finish.sheet.symm)

/-- An edge path avoids the positioned cut if its endpoints have the
same colour. This includes edges with no incident triangle. -/
theorem liftedEdgePoint_not_mem_cutGeodesicTrace (p : CutEdge v a S → EdgePosition)
    (edge : (liftedGraph v a).Adj u w) (same : u ∈ S ↔ w ∈ S) (t : unitInterval) :
    liftedEdgePoint v a edge t ∉ cutGeodesicTrace v a p := by
  rw [cutGeodesicTrace_eq_projective_trace,← liftedEdgePoint_eq_realization v a edge t,
    (cutNormalType v a S).mem_trace_on_edge_iff]
  rintro ⟨d,cell,_⟩
  obtain ⟨first,last⟩ := liftedGraphEdgeCell_ends v a edge
  have colours {z : V × Geometry.Schreier.Vertex a}
      (hz : (liftedGraphEdgeCell v a edge).HasVertex z) : z ∈ S ↔ u ∈ S := by
    rcases LiftedCell.eq_end_of_hasVertex first last hz edge.1.1 with eq | eq
    · rw [eq]
    · rw [eq]
      exact same.symm
  have hd := cutEdgeEnds v a S d
  exact d.property.2.2 ((colours (cell ▸ hd.2)).mpr ((colours (cell ▸ hd.1)).mp d.property.2.1))

private theorem directedCutParameter_eq (e : CutEdge v a S) (t : EdgePosition) :
    edgeParameter (cutEdgeCell v a S e).base
      ⟨(cutCoordinate v a e t).val,(cutCoordinate v a e t).property.1.le,
        (cutCoordinate v a e t).property.2.le⟩ =
      graphEdgeParameter v a e.property.1 ⟨t.val,t.property.1.le,t.property.2.le⟩ := by
  let E := (cutEdgeCell v a S e).base
  have possible (i : E.val) : i.val = e.val.1.1 ∨ i.val = e.val.2.1 := by
    simpa only [E,cutEdgeCell_vertices,Finset.mem_insert,Finset.mem_singleton] using i.property
  have different := edgeFirst_ne_edgeLast E
  have distinct := e.property.1.1.1
  apply Subtype.ext
  funext i
  rw [edgeParameter_coord,graphEdgeParameter_coord]
  rcases possible (edgeFirst E) with forward | backward
  · have other := (possible (edgeLast E)).resolve_left (fun same => different (forward.trans same.symm))
    change (edgeFirst (cutEdgeCell v a S e).base).val = _ at forward
    change (edgeLast (cutEdgeCell v a S e).base).val = _ at other
    rw [cutCoordinate,ite_eq_left forward,forward,other]
  · have other := (possible (edgeLast E)).resolve_right (fun same => different (backward.trans same.symm))
    have notFirst : (edgeFirst E).val ≠ e.val.1.1 := fun same => distinct (same.symm.trans backward)
    change (edgeFirst (cutEdgeCell v a S e).base).val ≠ _ at notFirst
    change (edgeFirst (cutEdgeCell v a S e).base).val = _ at backward
    change (edgeLast (cutEdgeCell v a S e).base).val = _ at other
    rw [cutCoordinate,ite_eq_right notFirst,backward,other]
    change (1 - (1 - (t : ℝ))) * (vertex K e.val.2.1).val i +
      (1 - (t : ℝ)) * (vertex K e.val.1.1).val i = _
    ring

theorem cutVertex_eq_liftedEdgePoint (e : CutEdge v a S) (t : EdgePosition) :
    cutVertex v a (fun _ => t) e =
      liftedEdgePoint v a e.property.1 ⟨t.val,t.property.1.le,t.property.2.le⟩ := by
  rw [← liftedEdgePoint_eq_realization]
  exact congrArg ((cutEdgeCell v a S e).realization (by decide)) (directedCutParameter_eq v a e t)

/-- The ordered position of a cut point on its edge becomes the
projective side parameter in the geodesic trace. -/
theorem liftedEdgePoint_mem_cutGeodesicTrace (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) :
    let t := sideParameter (p e).val
    let ht := sideParameter_mem (p e).property
    liftedEdgePoint v a e.property.1 ⟨t,ht.1.le,ht.2.le⟩ ∈ cutGeodesicTrace v a p := by
  change liftedEdgePoint v a e.property.1 _ ∈ cutTrace v a (projectivePositions p)
  let endpoint := projectivePositions p e
  have eq := cutVertex_eq_liftedEdgePoint v a e endpoint
  exact Or.inl ⟨e,eq⟩

theorem liftedEdgePoint_mem_cutGeodesicTrace_iff (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S)
    (t : unitInterval) :
    liftedEdgePoint v a e.property.1 t ∈ cutGeodesicTrace v a p ↔
      (t : ℝ) = sideParameter (p e).val := by
  constructor
  · intro hit
    change liftedEdgePoint v a e.property.1 t ∈ cutTrace v a (projectivePositions p) at hit
    rw [cutTrace,← liftedEdgePoint_eq_realization v a e.property.1 t,
      (cutNormalType v a S).mem_trace_on_edge_iff] at hit
    obtain ⟨d,cell,eq⟩ := hit
    have sameCell : cutEdgeCell v a S d = cutEdgeCell v a S e := cell
    obtain ⟨left,right⟩ := cutEdgeEnds v a S e
    obtain ⟨otherLeft,otherRight⟩ := cutEdgeEnds v a S d
    have sameLeft : d.val.1 = e.val.1 :=
      (LiftedCell.eq_end_of_hasVertex left right (sameCell ▸ otherLeft) e.property.1.1.ne).resolve_right
        (fun he => e.property.2.2 (he ▸ d.property.2.1))
    have sameRight : d.val.2 = e.val.2 :=
      (LiftedCell.eq_end_of_hasVertex left right (sameCell ▸ otherRight) e.property.1.1.ne).resolve_left
        (fun he => d.property.2.2 (he.symm ▸ e.property.2.1))
    have same : d = e := Subtype.ext (Prod.ext sameLeft sameRight)
    subst d
    rw [liftedEdgePoint_eq_realization] at eq
    have atT := cutVertex_eq_liftedEdgePoint v a e (projectivePositions p e)
    exact congrArg Subtype.val (liftedEdgePoint_injective v a e.property.1 (eq.symm.trans atT))
  · intro equal
    let r := projectivePositions p e
    have same : t = (⟨r.val,r.property.1.le,r.property.2.le⟩ : unitInterval) := Subtype.ext equal
    rw [same]
    exact liftedEdgePoint_mem_cutGeodesicTrace v a p e

/-- The usual edge path, with its endpoint sheets exposed in its type. -/
def liftedGraphEdgePath (edge : (liftedGraph v a).Adj u w) :
    Path (fiberAtVertex v a u.1 u.2).val (fiberAtVertex v a w.1 w.2).val where
  toFun := liftedEdgePoint v a edge
  continuous_toFun := by
    have chart : liftedEdgePoint v a edge = fun t =>
        (liftedGraphEdgeCell v a edge).realization (by decide) (graphEdgeParameter v a edge t) :=
      funext fun t => (liftedEdgePoint_eq_realization v a edge t).symm
    rw [chart]
    exact ((liftedGraphEdgeCell v a edge).realization (by decide)).continuous.comp (simplexPath _ _).continuous
  source' := by
    rw [← liftedEdgePoint_eq_realization]
    unfold graphEdgeParameter
    rw [Path.source]
    let i : (liftedGraphEdgeCell v a edge).base.val := ⟨u.1,(liftedGraphEdgeCell_ends v a edge).1.member⟩
    exact ((liftedGraphEdgeCell v a edge).realization_vertexFiber (by decide) i).trans
      (congrArg (fun sheet => (v.vertexFiber u.1 sheet).val) (liftedGraphEdgeCell_ends v a edge).1.sheet)
  target' := by
    rw [← liftedEdgePoint_eq_realization]
    unfold graphEdgeParameter
    rw [Path.target]
    let i : (liftedGraphEdgeCell v a edge).base.val := ⟨w.1,(liftedGraphEdgeCell_ends v a edge).2.member⟩
    exact ((liftedGraphEdgeCell v a edge).realization_vertexFiber (by decide) i).trans
      (congrArg (fun sheet => (v.vertexFiber w.1 sheet).val) (liftedGraphEdgeCell_ends v a edge).2.sheet)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.liftedEdgePoint_eq_face_path
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.liftedEdgePoint_not_mem_cutGeodesicTrace
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.liftedEdgePoint_mem_cutGeodesicTrace
