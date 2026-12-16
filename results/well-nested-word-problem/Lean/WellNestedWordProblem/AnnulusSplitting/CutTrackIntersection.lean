import WellNestedWordProblem.AnnulusSplitting.CutContact
import WellNestedWordProblem.AnnulusSplitting.ProjectiveCrossing
import WNNormalPatternChordContact

/-! The geometric realization of a shortest cut. A meeting in a face
either gives a transverse crossing of the hyperbolic chords or extends
to agreement at an endpoint on a lifted edge. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutTrackIntersection {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B S : Set (V × Geometry.Schreier.Vertex a)}

abbrev cutVertex (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) : CosetCover v a :=
  (cutNormalType v a S).realizeVertex (fun x => cutCoordinate v a x (p x)) e

abbrev cutArc (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S) :=
  (cutNormalType v a S).realizeArc (fun x => cutCoordinate v a x (p x)) g

/-- The affine trace of a positioned cut in the cyclic cover, including
edge endpoints and open normal arcs. -/
def cutTrace (p : CutEdge v a S → EdgePosition) : Set (CosetCover v a) :=
  (cutNormalType v a S).trace (fun e => cutCoordinate v a e (p e))

private def chartVertex (p : CutEdge v a S → EdgePosition) (f : CoverCell v a 3) (e : CutEdge v a S) :
    Coordinates :=
  faceCoordinates f.base (cutVertex v a p e).1.val

private theorem cornerWeight_chartVertex (p : CutEdge v a S → EdgePosition)
    (f : CoverCell v a 3) (e : CutEdge v a S) (c : Corner) :
    cornerWeight (chartVertex v a p f e) c = (cutVertex v a p e).1.val ((triangleCorners f.base).symm c).val := by
  cases c <;> rfl

private theorem chartVertex_affine (p : CutEdge v a S → EdgePosition)
    {f : CoverCell v a 3} {e : CutEdge v a S} (inc : (cutEdgeCell v a S e).Incidence f) :
    chartVertex v a p f e =
      directedAffine (idealSide f.base (cutEdgeCell v a S e).base inc.base_subset) (cutCoordinate v a e (p e)).val :=
  faceCoordinates_edgeParameter f.base _ inc.base_subset _

private theorem chartVertex_pos (p : CutEdge v a S → EdgePosition)
    (f : CoverCell v a 3) (e : CutEdge v a S) (c : Corner) :
    0 < cornerWeight (chartVertex v a p f e) c ↔
      ((triangleCorners f.base).symm c).val ∈ (cutEdgeCell v a S e).base.val := by
  rw [cornerWeight_chartVertex]
  exact (cutNormalType v a S).realizeVertex_support (fun x => cutCoordinate v a x (p x)) e _

private theorem chartVertex_boundary (p : CutEdge v a S → EdgePosition)
    {f : CoverCell v a 3} {e : CutEdge v a S} (inc : (cutEdgeCell v a S e).Incidence f) :
    BoundaryPoint (chartVertex v a p f e) := by
  classical
  have nonneg (c : Corner) : 0 ≤ cornerWeight (chartVertex v a p f e) c := by
    rw [cornerWeight_chartVertex]
    exact (cutVertex v a p e).1.property.1 _
  refine ⟨?_,nonneg,?_⟩
  · rw [chartVertex_affine v a p inc]
    have normalized (c d : Corner) (t : ℝ) : total (blend t (corner c) (corner d)) = 1 := by
      cases c <;> cases d <;> simp [blend,total,corner]
    exact normalized _ _ _
  · have missing : ∃ i, i ∈ f.base.val ∧ i ∉ (cutEdgeCell v a S e).base.val := by
      by_contra! all
      have equal := Finset.Subset.antisymm inc.base_subset all
      have card := congrArg Finset.card equal
      rw [(cutEdgeCell v a S e).base.property.2,f.base.property.2] at card
      omega
    obtain ⟨i,hi,absent⟩ := missing
    let c := triangleCorners f.base ⟨i,hi⟩
    have notPos := mt (chartVertex_pos v a p f e c).1 (show
      ((triangleCorners f.base).symm c).val ∉ (cutEdgeCell v a S e).base.val by
      simpa [c] using absent)
    exact ⟨c,le_antisymm (le_of_not_gt notPos) (nonneg c)⟩

private theorem chartVertex_cover (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S) (c : Corner) :
    0 < cornerWeight (chartVertex v a p g.face g.vertex) c ∨
      0 < cornerWeight (chartVertex v a p g.face ((cutNormalType v a S).other g).vertex) c := by
  classical
  let typ := cutNormalType v a S
  have ne : (cutEdgeCell v a S g.vertex).base ≠ (cutEdgeCell v a S (typ.other g).vertex).base :=
    fun eq => typ.other_edge g (LiftedCell.eq_of_same_base_incident (by decide)
      (typ.other_incidence g) g.property eq.symm)
  have cover : (cutEdgeCell v a S g.vertex).base.val ∪
      (cutEdgeCell v a S (typ.other g).vertex).base.val = g.face.base.val :=
    edges_cover_triangle g.property.base_subset (typ.other_incidence g).base_subset ne
  have mem : ((triangleCorners g.face.base).symm c).val ∈
      (cutEdgeCell v a S g.vertex).base.val ∪ (cutEdgeCell v a S (typ.other g).vertex).base.val := by
    rw [cover]
    exact ((triangleCorners g.face.base).symm c).property
  exact (Finset.mem_union.mp mem).imp (chartVertex_pos v a p g.face g.vertex c).2
    (chartVertex_pos v a p g.face (typ.other g).vertex c).2

private theorem cutVertex_last (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) :
    (cutVertex v a p e).1.val (edgeLast (cutEdgeCell v a S e).base).val = (cutCoordinate v a e (p e)).val := by
  let E := (cutEdgeCell v a S e).base
  let t : unitInterval := ⟨(cutCoordinate v a e (p e)).val,
    (cutCoordinate v a e (p e)).property.1.le,(cutCoordinate v a e (p e)).property.2.le⟩
  change (edgeParameter E t).val (edgeLast E).val = t.val
  rw [edgeParameter_coord]
  simp [vertex,(edgeFirst_ne_edgeLast E).symm]

private theorem cutVertex_data_of_chart_eq (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3} {eA : CutEdge v a A} {eB : CutEdge v a B}
    (incA : (cutEdgeCell v a A eA).Incidence f) (incB : (cutEdgeCell v a B eB).Incidence f)
    (equal : chartVertex v a pA f eA = chartVertex v a pB f eB) :
    cutEdgeCell v a A eA = cutEdgeCell v a B eB ∧
      cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB) := by
  classical
  have base : (cutEdgeCell v a A eA).base = (cutEdgeCell v a B eB).base := by
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ f.base.val
    · let c := triangleCorners f.base ⟨i,hi⟩
      have vertex : ((triangleCorners f.base).symm c).val = i :=
        congrArg Subtype.val ((triangleCorners f.base).symm_apply_apply ⟨i,hi⟩)
      have first := chartVertex_pos v a pA f eA c
      have second := chartVertex_pos v a pB f eB c
      rw [vertex,equal] at first
      rw [vertex] at second
      exact first.symm.trans second
    · exact iff_of_false (fun m => hi (incA.base_subset m)) (fun m => hi (incB.base_subset m))
  have cell := LiftedCell.eq_of_same_base_incident (by decide) incA incB base
  refine ⟨cell,Subtype.ext ?_⟩
  let i := (edgeLast (cutEdgeCell v a A eA).base).val
  let c := triangleCorners f.base ⟨i,incA.base_subset (edgeLast (cutEdgeCell v a A eA).base).property⟩
  have vertex : ((triangleCorners f.base).symm c).val = i :=
    congrArg Subtype.val ((triangleCorners f.base).symm_apply_apply _)
  have values := congrArg (fun point => cornerWeight point c) equal
  rw [cornerWeight_chartVertex,cornerWeight_chartVertex,vertex] at values
  have sameLast : i = (edgeLast (cutEdgeCell v a B eB).base).val :=
    congrArg (fun e : CoverCell v a 2 => (edgeLast e.base).val) cell
  calc
    _ = (cutVertex v a pA eA).1.val i := (cutVertex_last v a pA eA).symm
    _ = (cutVertex v a pB eB).1.val i := values
    _ = _ := (congrArg (cutVertex v a pB eB).1.val sameLast).trans (cutVertex_last v a pB eB)

private def cutGermSide (g : CutGerm v a S) : DirectedSide :=
  idealSide g.face.base (cutEdgeCell v a S g.vertex).base g.property.base_subset

private theorem chartVertex_at_germ (p : CutEdge v a S → EdgePosition) {f : CoverCell v a 3}
    (g : CutGerm v a S) (face : g.face = f) :
    chartVertex v a p f g.vertex =
      directedAffine (cutGermSide v a g) (cutCoordinate v a g.vertex (p g.vertex)).val := by
  subst f
  exact chartVertex_affine v a p g.property

private theorem affine_test_transfers (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3}
    (g g' : CutGerm v a A) (h h' : CutGerm v a B)
    (gf : g.face = f) (gf' : g'.face = f) (hf : h.face = f) (hf' : h'.face = f)
    (cross : determinant (chartVertex v a pA f g.vertex) (chartVertex v a pA f g'.vertex)
        (chartVertex v a pB f h.vertex) *
      determinant (chartVertex v a pA f g.vertex) (chartVertex v a pA f g'.vertex)
        (chartVertex v a pB f h'.vertex) < 0) :
    chordSideProduct (cutGermPoint v a pA g) (cutGermPoint v a pA g')
      (cutGermPoint v a pB h) (cutGermPoint v a pB h') < 0 := by
  rw [chartVertex_at_germ v a pA g gf,chartVertex_at_germ v a pA g' gf',
    chartVertex_at_germ v a pB h hf,chartVertex_at_germ v a pB h' hf'] at cross
  exact (directed_chordSideProduct_neg_iff _ _ _ _ _ _ _ _).mp cross

private theorem chartArc_in_face (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S)
    (t : unitInterval) {f : CoverCell v a 3} (same : g.face = f) :
    faceCoordinates f.base (cutArc v a p g t).1.val =
      blend t.val (chartVertex v a p f g.vertex)
        (chartVertex v a p f ((cutNormalType v a S).other g).vertex) := by
  subst f
  exact realizeArc_faceCoordinates (s := cutNormalType v a S) (fun e => cutCoordinate v a e (p e)) g t

private theorem cutArc_same_face_of_hit (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (g : CutGerm v a A) (h : CutGerm v a B)
    {t u : unitInterval} (ht : t.val ∈ Ioo 0 1) (hu : u.val ∈ Ioo 0 1)
    (hit : cutArc v a pA g t = cutArc v a pB h u) : g.face = h.face := by
  classical
  have base : g.face.base = h.face.base := by
    apply Subtype.ext
    ext i
    rw [← (cutNormalType v a A).realizeArc_support _ g t ht i,
      ← (cutNormalType v a B).realizeArc_support _ h u hu i,hit]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (g.face.base.property.2.symm ▸ (by decide : 0 < 3))
  have hi' : i ∈ h.face.base.val := by rw [← base]; exact hi
  have left := (cutNormalType v a A).realizeArc_sheetAt (fun e => cutCoordinate v a e (pA e)) g t ⟨i,hi⟩
  have right := (cutNormalType v a B).realizeArc_sheetAt (fun e => cutCoordinate v a e (pB e)) h u ⟨i,hi'⟩
  exact LiftedCell.eq_of_base_and_sheet base hi hi'
    (left.symm.trans ((congrArg (fun z => v.sheetAt z i) hit).trans right))

/-- A meeting of two open arcs is transverse or gives a common endpoint
on a boundary edge of the lifted triangle. -/
private theorem crossing_or_shared_endpoint_in_face_of_cutArcs_hit (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (g : CutGerm v a A) (h : CutGerm v a B)
    {t u : unitInterval} (ht : t.val ∈ Ioo 0 1) (hu : u.val ∈ Ioo 0 1)
    (hit : cutArc v a pA g t = cutArc v a pB h u) :
    cutFaceChordsCross v a pA pB g.face ∨
      ∃ (eA : CutEdge v a A) (eB : CutEdge v a B), (cutEdgeCell v a A eA).Incidence g.face ∧
        cutEdgeCell v a A eA = cutEdgeCell v a B eB ∧
          cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB) := by
  let g' := (cutNormalType v a A).other g
  let h' := (cutNormalType v a B).other h
  have face := cutArc_same_face_of_hit v a pA pB g h ht hu hit
  have faceA : g'.face = g.face := (cutNormalType v a A).other_face g
  have faceB : h'.face = g.face := ((cutNormalType v a B).other_face h).trans face.symm
  have incA : (cutEdgeCell v a A g'.vertex).Incidence g.face := (cutNormalType v a A).other_incidence g
  have incB : (cutEdgeCell v a B h'.vertex).Incidence g.face := faceB ▸ h'.property
  have meet := congrArg (fun z : CosetCover v a => faceCoordinates g.face.base z.1.val) hit
  rw [chartArc_in_face v a pA g t rfl,chartArc_in_face v a pB h u face.symm] at meet
  rcases shared_endpoint_or_transverse_of_blend_eq
      (chartVertex_boundary v a pA g.property) (chartVertex_boundary v a pA incA)
      (chartVertex_boundary v a pB incB) (chartVertex_cover v a pA g) ht hu meet with same | same | cross
  · exact Or.inr ⟨g.vertex,h'.vertex,g.property,cutVertex_data_of_chart_eq v a pA pB g.property incB same.symm⟩
  · exact Or.inr ⟨g'.vertex,h'.vertex,incA,cutVertex_data_of_chart_eq v a pA pB incA incB same.symm⟩
  · exact Or.inl ⟨g,h,rfl,face.symm,
      affine_test_transfers v a pA pB g g' h h' rfl faceA face.symm faceB cross.1,
      affine_test_transfers v a pB pA h h' g g' face.symm faceB rfl faceA cross.2⟩

/-- A meeting of two open arcs in the cover is either transverse or
gives a common edge endpoint of the two cuts. -/
theorem crossing_or_shared_endpoint_of_cutArcs_hit (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (g : CutGerm v a A) (h : CutGerm v a B)
    {t u : unitInterval} (ht : t.val ∈ Ioo 0 1) (hu : u.val ∈ Ioo 0 1)
    (hit : cutArc v a pA g t = cutArc v a pB h u) :
    cutFaceChordsCross v a pA pB g.face ∨
      ∃ (eA : CutEdge v a A) (eB : CutEdge v a B), cutEdgeCell v a A eA = cutEdgeCell v a B eB ∧
        cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB) :=
  (crossing_or_shared_endpoint_in_face_of_cutArcs_hit v a pA pB g h ht hu hit).imp id
    (fun ⟨eA,eB,_,data⟩ => ⟨eA,eB,data⟩)

private theorem cutVertex_sheetAt (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S)
    (i : (cutEdgeCell v a S e).base.val) :
    v.sheetAt (cutVertex v a p e) i.val = (cutEdgeCell v a S e).sheet i :=
  (cutEdgeCell v a S e).sheetAt_realization (by decide) _ i

private theorem cutVertex_data_of_eq (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {eA : CutEdge v a A} {eB : CutEdge v a B}
    (equal : cutVertex v a pA eA = cutVertex v a pB eB) :
    cutEdgeCell v a A eA = cutEdgeCell v a B eB ∧
      cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB) := by
  classical
  have base : (cutEdgeCell v a A eA).base = (cutEdgeCell v a B eB).base := by
    apply Subtype.ext
    ext i
    have hA := (cutNormalType v a A).realizeVertex_support (fun e => cutCoordinate v a e (pA e)) eA i
    have hB := (cutNormalType v a B).realizeVertex_support (fun e => cutCoordinate v a e (pB e)) eB i
    change (0 < (cutVertex v a pA eA).1.val i) ↔ i ∈ (cutEdgeCell v a A eA).base.val at hA
    change (0 < (cutVertex v a pB eB).1.val i) ↔ i ∈ (cutEdgeCell v a B eB).base.val at hB
    rw [equal] at hA
    exact hA.symm.trans hB
  let i := edgeLast (cutEdgeCell v a A eA).base
  have other : i.val ∈ (cutEdgeCell v a B eB).base.val := by rw [← base]; exact i.property
  have cell := LiftedCell.eq_of_base_and_sheet base i.property other
    ((cutVertex_sheetAt v a pA eA i).symm.trans
      ((congrArg (fun z => v.sheetAt z i.val) equal).trans
        (cutVertex_sheetAt v a pB eB ⟨i.val,other⟩)))
  refine ⟨cell,Subtype.ext ?_⟩
  have sameLast : i.val = (edgeLast (cutEdgeCell v a B eB).base).val :=
    congrArg (fun e : CoverCell v a 2 => (edgeLast e.base).val) cell
  calc
    _ = (cutVertex v a pA eA).1.val i.val := (cutVertex_last v a pA eA).symm
    _ = (cutVertex v a pB eB).1.val i.val := congrArg (fun z : CosetCover v a => z.1.val i.val) equal
    _ = _ := (congrArg (cutVertex v a pB eB).1.val sameLast).trans (cutVertex_last v a pB eB)

private theorem cutVertex_ne_cutArc_interior (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (e : CutEdge v a A) (h : CutGerm v a B)
    {u : unitInterval} (hu : u.val ∈ Ioo 0 1) : cutVertex v a pA e ≠ cutArc v a pB h u := by
  classical
  intro equal
  have support : (cutEdgeCell v a A e).base.val = h.face.base.val := by
    ext i
    have vertex := (cutNormalType v a A).realizeVertex_support (fun e => cutCoordinate v a e (pA e)) e i
    have arc := (cutNormalType v a B).realizeArc_support (fun e => cutCoordinate v a e (pB e)) h u hu i
    change (0 < (cutVertex v a pA e).1.val i) ↔ i ∈ (cutEdgeCell v a A e).base.val at vertex
    change (0 < (cutArc v a pB h u).1.val i) ↔ i ∈ h.face.base.val at arc
    rw [equal] at vertex
    exact vertex.symm.trans arc
  have card := congrArg Finset.card support
  rw [(cutEdgeCell v a A e).base.property.2,h.face.base.property.2] at card
  omega

omit [Fintype V] in
private theorem same_direction_of_cutEdgeCell_eq {eA : CutEdge v a A} {eB : CutEdge v a B}
    (cell : cutEdgeCell v a A eA = cutEdgeCell v a B eB)
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y) : eA.val = eB.val := by
  obtain ⟨first,last⟩ := cutEdgeEnds v a A eA
  obtain ⟨firstB,lastB⟩ := cutEdgeEnds v a B eB
  have ends := eq_end_of_hasVertex first last (cell.symm ▸ firstB) eA.property.1.1.ne
  have ends' := eq_end_of_hasVertex first last (cell.symm ▸ lastB) eA.property.1.1.ne
  rcases ends with start | start <;> rcases ends' with finish | finish
  · exact (eB.property.1.ne (start.trans finish.symm)).elim
  · exact (Prod.ext start finish).symm
  · exact (noEdge ⟨eA.property.2.1,finish ▸ eB.property.2.2⟩
      ⟨start ▸ eB.property.2.1,eA.property.2.2⟩ eA.property.1).elim
  · exact (eB.property.1.ne (start.trans finish.symm)).elim

omit [Fintype V] in
private theorem cutEdgesCoincide_of_same_cell (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {eA : CutEdge v a A} {eB : CutEdge v a B}
    (cell : cutEdgeCell v a A eA = cutEdgeCell v a B eB)
    (coord : cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB))
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y) : cutEdgesCoincide v a pA pB eA eB := by
  have direction := same_direction_of_cutEdgeCell_eq v a cell noEdge
  have coords (x : EdgePosition) : cutCoordinate v a eA x = cutCoordinate v a eB x := by
    unfold cutCoordinate
    rw [cell,direction]
  rw [coords] at coord
  refine ⟨direction,?_⟩
  simpa only [cutCoordinate_cutCoordinate] using congrArg (cutCoordinate v a eB) coord

private theorem cutTrace_transverse_or_shared_endpoint (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition)
    {z : CosetCover v a} (inA : z ∈ cutTrace v a pA) (inB : z ∈ cutTrace v a pB) :
    (∃ f : CoverCell v a 3, cutFaceChordsCross v a pA pB f ∧
      ∀ i : f.base.val, activeVertex v a z (liftedCellVertex v a f i)) ∨
    ∃ (eA : CutEdge v a A) (eB : CutEdge v a B), cutEdgeCell v a A eA = cutEdgeCell v a B eB ∧
      cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB) := by
  rcases inA with ⟨eA,equalA⟩ | ⟨g,t,ht,equalA⟩ <;> rcases inB with ⟨eB,equalB⟩ | ⟨h,u,hu,equalB⟩
  · exact Or.inr ⟨eA,eB,cutVertex_data_of_eq v a pA pB (equalA.trans equalB.symm)⟩
  · exact (cutVertex_ne_cutArc_interior v a pA pB eA h hu (equalA.trans equalB.symm)).elim
  · exact (cutVertex_ne_cutArc_interior v a pB pA eB g ht (equalB.trans equalA.symm)).elim
  · rcases crossing_or_shared_endpoint_of_cutArcs_hit v a pA pB g h ht hu
      (equalA.trans equalB.symm) with cross | shared
    · refine Or.inl ⟨g.face,cross,fun i => ?_⟩
      rw [←equalA]
      exact ⟨((cutNormalType v a A).realizeArc_support _ g t ht i.val).mpr i.property,
        (cutNormalType v a A).realizeArc_sheetAt _ g t i⟩
    · exact Or.inr shared

private theorem coincident_endpoint_of_cutTrace_hit (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition)
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y)
    (noCross : ∀ f, ¬ cutFaceChordsCross v a pA pB f)
    {z : CosetCover v a} (inA : z ∈ cutTrace v a pA) (inB : z ∈ cutTrace v a pB) :
    ∃ (eA : CutEdge v a A) (eB : CutEdge v a B), cutEdgesCoincide v a pA pB eA eB := by
  rcases cutTrace_transverse_or_shared_endpoint v a pA pB inA inB with ⟨f,cross,_⟩ | ⟨eA,eB,cell,pos⟩
  · exact (noCross f cross).elim
  · exact ⟨eA,eB,cutEdgesCoincide_of_same_cell v a pA pB cell pos noEdge⟩

private theorem reparametrized_traces_same_end (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (same : FiniteDifference A B) (connected : (liftedGraph v a).Preconnected)
    (arcsA : (cutNormalType v a A).arcGraph.Preconnected)
    (arcsB : (cutNormalType v a B).arcGraph.Preconnected)
    {changePosition : EdgePosition → EdgePosition} (injective : Function.Injective changePosition)
    (noCross : ∀ f, ¬ cutFaceChordsCross v a (changePosition ∘ mA.positions) (changePosition ∘ mB.positions) f) :
    cutTrace v a (changePosition ∘ mA.positions) = cutTrace v a (changePosition ∘ mB.positions) ∨
      Disjoint (cutTrace v a (changePosition ∘ mA.positions)) (cutTrace v a (changePosition ∘ mB.positions)) := by
  let traceA := cutTrace v a (changePosition ∘ mA.positions)
  let traceB := cutTrace v a (changePosition ∘ mB.positions)
  change traceA = traceB ∨ Disjoint traceA traceB
  by_cases meet : ∃ z, z ∈ traceA ∧ z ∈ traceB
  · obtain ⟨z,zA,zB⟩ := meet
    let _ := graphLocallyFinite v a
    obtain ⟨_,_,_,_,noEdge⟩ := mA.cut.uncross_minimum mB.cut same mA.weight mB.weight
    obtain ⟨eA,eB,agree⟩ := coincident_endpoint_of_cutTrace_hit v a _ _ noEdge noCross zA zB
    obtain ⟨equal,positions⟩ := ShortestCut.eq_of_common_endpoint v a mA mB same connected arcsA arcsB
      (eA := eA) (eB := eB) ⟨agree.1,injective agree.2⟩
    subst B
    exact Or.inl (congrArg (fun p => cutTrace v a (changePosition ∘ p)) (funext positions))
  · right
    rw [Set.disjoint_left]
    intro z zA zB
    exact meet ⟨z,zA,zB⟩

/-- In the same orientation, connected shortest cuts have equal or
disjoint geometric traces. -/
theorem ShortestCut.cutTrace_eq_or_disjoint_same_end (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (same : FiniteDifference A B) (connected : (liftedGraph v a).Preconnected)
    (arcsA : (cutNormalType v a A).arcGraph.Preconnected)
    (arcsB : (cutNormalType v a B).arcGraph.Preconnected) :
    cutTrace v a mA.positions = cutTrace v a mB.positions ∨
      Disjoint (cutTrace v a mA.positions) (cutTrace v a mB.positions) :=
  reparametrized_traces_same_end v a mA mB same connected arcsA arcsB (changePosition := id)
    Function.injective_id (fun f => (ShortestCut.compare_same_end v a mA mB same f).2)

/-- Reversing the orientation of a cut retains its geometric trace. -/
theorem cutTrace_complement (p : CutEdge v a S → EdgePosition) :
    cutTrace v a (fun e : CutEdge v a Sᶜ => DirectedSide.reversePosition (p (flipCutEdge v a S e))) =
      cutTrace v a p := by
  unfold cutTrace
  rw [cutNormalType_complement_eq_reindex v a]
  have coords :
      (fun e : CutEdge v a Sᶜ => cutCoordinate v a e (DirectedSide.reversePosition (p (flipCutEdge v a S e)))) =
      (fun e : CutEdge v a S => cutCoordinate v a e (p e)) ∘ flipCutEdge v a S := by
    funext e
    exact cutCoordinate_complement v a e (p (flipCutEdge v a S e))
  rw [coords,NormalType.trace_reindex]

private theorem reparametrized_traces (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f)
    (arcsA : (cutNormalType v a A).arcGraph.Preconnected)
    (arcsB : (cutNormalType v a B).arcGraph.Preconnected)
    {changePosition : EdgePosition → EdgePosition} (injective : Function.Injective changePosition)
    (reverse : ∀ x, changePosition (DirectedSide.reversePosition x) = DirectedSide.reversePosition (changePosition x))
    (crossing : ∀ {C D : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a C → EdgePosition)
      (q : CutEdge v a D → EdgePosition) (f : CoverCell v a 3),
        cutFaceChordsCross v a (changePosition ∘ p) (changePosition ∘ q) f → cutFaceChordsCross v a p q f) :
    cutTrace v a (changePosition ∘ mA.positions) = cutTrace v a (changePosition ∘ mB.positions) ∨
      Disjoint (cutTrace v a (changePosition ∘ mA.positions)) (cutTrace v a (changePosition ∘ mB.positions)) := by
  let _ := graphLocallyFinite v a
  rcases mA.cut.same_or_complement connected noThree mB.cut with same | opposite
  · exact reparametrized_traces_same_end v a mA mB same connected arcsA arcsB injective
      (fun f hit => (ShortestCut.compare_same_end v a mA mB same f).2 (crossing _ _ _ hit))
  · let mC := ShortestCut.complement v a mB
    have arcsC : (cutNormalType v a Bᶜ).arcGraph.Preconnected := by
      rw [cutNormalType_complement_eq_reindex v a,NormalType.preconnected_reindex_iff]
      exact arcsB
    have trace : cutTrace v a (changePosition ∘ mC.positions) = cutTrace v a (changePosition ∘ mB.positions) := by
      have coords : changePosition ∘ mC.positions =
          fun e : CutEdge v a Bᶜ => DirectedSide.reversePosition (changePosition (mB.positions (flipCutEdge v a B e))) :=
        funext fun e => reverse _
      rw [coords]
      exact cutTrace_complement v a (changePosition ∘ mB.positions)
    rw [← trace]
    exact reparametrized_traces_same_end v a mA mC opposite connected arcsA arcsC injective
      (fun f hit => (ShortestCut.compare_same_end v a mA mC opposite f).2 (crossing _ _ _ hit))

/-- Connected shortest cuts in a two-ended cyclic cover coincide or
are disjoint as affine traces, independently of cut orientation. -/
theorem ShortestCut.cutTrace_eq_or_disjoint (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f)
    (arcsA : (cutNormalType v a A).arcGraph.Preconnected)
    (arcsB : (cutNormalType v a B).arcGraph.Preconnected) :
    cutTrace v a mA.positions = cutTrace v a mB.positions ∨
      Disjoint (cutTrace v a mA.positions) (cutTrace v a mB.positions) :=
  reparametrized_traces v a mA mB connected noThree arcsA arcsB (changePosition := id)
    Function.injective_id (fun _ => rfl) (fun _ _ _ h => h)

private def projectivePosition (x : EdgePosition) : EdgePosition :=
  ⟨sideParameter x.val,sideParameter_mem x.property⟩

private theorem projectivePosition_strictMono : StrictMono projectivePosition := by
  intro x y less
  exact sideParameter_strictMonoOn x.property y.property less

private theorem projectivePosition_reverse (x : EdgePosition) :
    projectivePosition (DirectedSide.reversePosition x) = DirectedSide.reversePosition (projectivePosition x) :=
  Subtype.ext (sideParameter_mirror x.val)

omit [Fintype V] in
private theorem cutCoordinate_projectivePosition (e : CutEdge v a S) (x : EdgePosition) :
    cutCoordinate v a e (projectivePosition x) = projectivePosition (cutCoordinate v a e x) := by
  unfold cutCoordinate
  split_ifs
  · rfl
  · exact (projectivePosition_reverse x).symm

private theorem chordSideProduct_neg_of_projective (s d e f : DirectedSide)
    (x y z w : EdgePosition)
    (cross : chordSideProduct (s.point (projectivePosition x)) (d.point (projectivePosition y))
      (e.point (projectivePosition z)) (f.point (projectivePosition w)) < 0) :
    chordSideProduct (s.point x) (d.point y) (e.point z) (f.point w) < 0 := by
  have h := (directed_chordSideProduct_neg_iff s d e f
    (projectivePosition x) (projectivePosition y) (projectivePosition z) (projectivePosition w)).mpr cross
  simpa only [projectivePosition,chordSideProduct,directed_side_coordinates,directedAffine] using h

omit [Fintype V] in
private theorem cutFaceChordsCross_of_projective (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (cross : cutFaceChordsCross v a (projectivePosition ∘ pA) (projectivePosition ∘ pB) f) :
    cutFaceChordsCross v a pA pB f := by
  obtain ⟨g,h,gf,hf,left,right⟩ := cross
  have point {C : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a C → EdgePosition) (j : CutGerm v a C) :
      cutGermPoint v a (projectivePosition ∘ p) j =
        (cutGermSide v a j).point (projectivePosition (cutCoordinate v a j.vertex (p j.vertex))) := by
    change (cutGermSide v a j).point (cutCoordinate v a j.vertex (projectivePosition (p j.vertex))) = _
    rw [cutCoordinate_projectivePosition]
  simp only [point] at left right
  exact ⟨g,h,gf,hf,chordSideProduct_neg_of_projective _ _ _ _ _ _ _ _ left,
    chordSideProduct_neg_of_projective _ _ _ _ _ _ _ _ right⟩

/-- The trace in the projective triangular charts, in which hyperbolic
geodesics are straight segments. -/
def cutGeodesicTrace (p : CutEdge v a S → EdgePosition) : Set (CosetCover v a) :=
  cutTrace v a (projectivePosition ∘ p)

theorem cutGeodesicTrace_eq_projective_trace (p : CutEdge v a S → EdgePosition) :
    cutGeodesicTrace v a p =
      (cutNormalType v a S).trace (projectivePositions (fun i => cutCoordinate v a i (p i))) :=
  congrArg (cutNormalType v a S).trace (funext fun e => cutCoordinate_projectivePosition v a e (p e))

/-- A common point of the geodesic traces is in the interior of a
transverse face unless the cuts share a placed edge endpoint. -/
theorem cutGeodesicTrace_transverse_or_shared_endpoint (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {z : CosetCover v a}
    (hit : z ∈ cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) :
    (∃ f : CoverCell v a 3, cutFaceChordsCross v a pA pB f ∧
      ∀ i : f.base.val, activeVertex v a z (liftedCellVertex v a f i)) ∨
    ∃ (eA : CutEdge v a A) (eB : CutEdge v a B), cutEdgeCell v a A eA = cutEdgeCell v a B eB ∧
      cutCoordinate v a eA (pA eA) = cutCoordinate v a eB (pB eB) := by
  rcases cutTrace_transverse_or_shared_endpoint v a (projectivePosition ∘ pA) (projectivePosition ∘ pB)
      hit.1 hit.2 with ⟨f,cross,active⟩ | ⟨eA,eB,cell,pos⟩
  · exact Or.inl ⟨f,cutFaceChordsCross_of_projective v a pA pB f cross,active⟩
  · refine Or.inr ⟨eA,eB,cell,projectivePosition_strictMono.injective ?_⟩
    simpa only [Function.comp_apply,cutCoordinate_projectivePosition] using pos

/-- A common point which is not a placed edge vertex lies in an open
triangle. There the crossing is transverse or there is a second
common point on a boundary edge of that triangle. -/
theorem cutGeodesicTrace_inter_at_vertex_or_face (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {z : CosetCover v a}
    (hit : z ∈ cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) :
    (∃ (eA : CutEdge v a A) (eB : CutEdge v a B),
      (cutNormalType v a A).realizeVertex (projectivePositions (fun e => cutCoordinate v a e (pA e))) eA = z ∧
        (cutNormalType v a B).realizeVertex (projectivePositions (fun e => cutCoordinate v a e (pB e))) eB = z) ∨
    ∃ f : CoverCell v a 3, (∀ i : f.base.val, activeVertex v a z (liftedCellVertex v a f i)) ∧
      (cutFaceChordsCross v a pA pB f ∨
        ∃ y ∈ (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) ∩ range (f.realization (by decide)), y ≠ z) := by
  let p := projectivePosition ∘ pA
  let q := projectivePosition ∘ pB
  have inA : z ∈ cutTrace v a p := hit.1
  have inB : z ∈ cutTrace v a q := hit.2
  rcases inA with ⟨eA,equalA⟩ | ⟨g,t,ht,equalA⟩ <;> rcases inB with ⟨eB,equalB⟩ | ⟨h,u,hu,equalB⟩
  · simp only [p,q,Function.comp_apply,cutCoordinate_projectivePosition] at equalA equalB
    exact Or.inl ⟨eA,eB,equalA,equalB⟩
  · exact (cutVertex_ne_cutArc_interior v a p q eA h hu (equalA.trans equalB.symm)).elim
  · exact (cutVertex_ne_cutArc_interior v a q p eB g ht (equalB.trans equalA.symm)).elim
  · refine Or.inr ⟨g.face,fun i => ?_,?_⟩
    · rw [←equalA]
      exact ⟨((cutNormalType v a A).realizeArc_support _ g t ht i.val).mpr i.property,
        (cutNormalType v a A).realizeArc_sheetAt _ g t i⟩
    · rcases crossing_or_shared_endpoint_in_face_of_cutArcs_hit v a p q g h ht hu
        (equalA.trans equalB.symm) with cross | ⟨eA,eB,inc,cell,pos⟩
      · exact Or.inl (cutFaceChordsCross_of_projective v a pA pB g.face cross)
      · let y := cutVertex v a p eA
        have equal : y = cutVertex v a q eB := by
          let place (c : CoverCell v a 2) (r : EdgePosition) :=
            c.realization (by decide) (edgeParameter c.base ⟨r.val,r.property.1.le,r.property.2.le⟩)
          change place (cutEdgeCell v a A eA) (cutCoordinate v a eA (p eA)) =
            place (cutEdgeCell v a B eB) (cutCoordinate v a eB (q eB))
          rw [cell,pos]
        have onFace : y ∈ range (g.face.realization (by decide)) := by
          let c := cutCoordinate v a eA (p eA)
          let t : unitInterval := ⟨c.val,c.property.1.le,c.property.2.le⟩
          let s := edgeParameter (cutEdgeCell v a A eA).base t
          let r : simplex g.face.base.val := ⟨s.val,s.property.1,s.property.2.1,
            fun i hi => s.property.2.2 i (fun inEdge => hi (inc.base_subset inEdge))⟩
          exact ⟨r,(LiftedCell.realization_incidence (by decide) (by decide) inc s r rfl).symm⟩
        exact Or.inr ⟨y,⟨⟨Or.inl ⟨eA,rfl⟩,Or.inl ⟨eB,equal.symm⟩⟩,onFace⟩,
          fun same => cutVertex_ne_cutArc_interior v a p p eA g ht (same.trans equalA.symm)⟩
/-- The equal-or-disjoint alternative for the geodesic realizations of
two shortest cuts in the same two-ended cover. -/
theorem ShortestCut.cutGeodesicTrace_eq_or_disjoint (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f)
    (arcsA : (cutNormalType v a A).arcGraph.Preconnected)
    (arcsB : (cutNormalType v a B).arcGraph.Preconnected) :
    cutGeodesicTrace v a mA.positions = cutGeodesicTrace v a mB.positions ∨
      Disjoint (cutGeodesicTrace v a mA.positions) (cutGeodesicTrace v a mB.positions) :=
  reparametrized_traces v a mA mB connected noThree arcsA arcsB projectivePosition_strictMono.injective
    projectivePosition_reverse (fun p q f => cutFaceChordsCross_of_projective v a p q f)

/-- The weight and length conditions on a shortest essential normal
placement, with the weight minimized first. -/
structure ShortestEssentialNormalPlacement {n : ℕ}
    (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (p : Positions n) : Prop where
  essential : EssentialForEdgePaths v a s
  least : ∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin k)),
    EssentialForEdgePaths v a r → n ≤ k
  shortest : ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
    EssentialForEdgePaths v a r →
      hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q

/-- Scott–Swarup's coincidence-or-disjointness alternative for the
connected shortest essential normal patterns in a two-ended cover. -/
theorem shortest_essential_geodesic_traces_eq_or_disjoint {n m : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)}
    {r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin m)}
    {p : Positions n} {q : Positions m}
    (minS : ShortestEssentialNormalPlacement v a s p)
    (minR : ShortestEssentialNormalPlacement v a r q)
    (arcsS : s.arcGraph.Preconnected) (arcsR : r.arcGraph.Preconnected)
    (connected : (liftedGraph v a).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v a).end, Function.Injective f) :
    s.trace (projectivePositions p) = r.trace (projectivePositions q) ∨
      Disjoint (s.trace (projectivePositions p)) (r.trace (projectivePositions q)) := by
  obtain ⟨A,mA,numberA,normalA,posA⟩ := exists_cut_of_shortest_edgeEssential_pattern v a p
    minS.essential connected minS.least minS.shortest
  obtain ⟨B,mB,numberB,normalB,posB⟩ := exists_cut_of_shortest_edgeEssential_pattern v a q
    minR.essential connected minR.least minR.shortest
  have arcsA : (cutNormalType v a A).arcGraph.Preconnected :=
    (NormalType.preconnected_reindex_iff _ numberA).mp (normalA ▸ arcsS)
  have arcsB : (cutNormalType v a B).arcGraph.Preconnected :=
    (NormalType.preconnected_reindex_iff _ numberB).mp (normalB ▸ arcsR)
  have traceA : s.trace (projectivePositions p) = cutGeodesicTrace v a mA.positions := by
    rw [normalA,posA,cutGeodesicTrace_eq_projective_trace]
    exact (cutNormalType v a A).trace_reindex
      (projectivePositions (fun i => cutCoordinate v a i (mA.positions i))) numberA
  have traceB : r.trace (projectivePositions q) = cutGeodesicTrace v a mB.positions := by
    rw [normalB,posB,cutGeodesicTrace_eq_projective_trace]
    exact (cutNormalType v a B).trace_reindex
      (projectivePositions (fun i => cutCoordinate v a i (mB.positions i))) numberB
  rw [traceA,traceB]
  exact ShortestCut.cutGeodesicTrace_eq_or_disjoint v a mA mB connected noThree arcsA arcsB

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.crossing_or_shared_endpoint_of_cutArcs_hit
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_transverse_or_shared_endpoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_inter_at_vertex_or_face
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.cutTrace_eq_or_disjoint_same_end
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.cutTrace_eq_or_disjoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.cutGeodesicTrace_eq_or_disjoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.shortest_essential_geodesic_traces_eq_or_disjoint
