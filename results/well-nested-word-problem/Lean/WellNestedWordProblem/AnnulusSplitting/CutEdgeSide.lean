import WellNestedWordProblem.AnnulusSplitting.CutFaceGluing

/-! Signed levels on all lifted graph edges, with the same signs as the
levels of the incident triangles. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutEdgeSide {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a S → EdgePosition) {u w : V × Geometry.Schreier.Vertex a}

/-- A signed affine level in the edge parameter. A crossed edge is
measured from its inside endpoint. -/
def cutGraphEdgeLevel (edge : (liftedGraph v a).Adj u w) (t : unitInterval) : ℝ :=
  open Classical in
  if hu : u ∈ S then
    if hw : w ∈ S then 1 else sideParameter (p ⟨(u,w),edge,hu,hw⟩).val - (t : ℝ)
  else
    if hw : w ∈ S then sideParameter (p ⟨(w,u),edge.symm,hw,hu⟩).val - (1 - (t : ℝ)) else -1

omit [Fintype V] in
theorem continuous_cutGraphEdgeLevel (edge : (liftedGraph v a).Adj u w) :
    Continuous (cutGraphEdgeLevel v a p edge) := by
  classical
  unfold cutGraphEdgeLevel
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_const.sub (continuous_const.sub continuous_subtype_val)
  · exact continuous_const

def edgeParameterPath (t r : unitInterval) : Path t r where
  toFun s := ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (r : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1)
      (mul_nonneg s.property.1 r.property.1),
    calc
      _ ≤ (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 := add_le_add
        (mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr s.property.2))
        (mul_le_mul_of_nonneg_left r.property.2 s.property.1)
      _ = 1 := by ring⟩
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _
  source' := Subtype.ext (by change (1 - (0 : ℝ)) * (t : ℝ) + 0 * (r : ℝ) = _; ring)
  target' := Subtype.ext (by change (1 - (1 : ℝ)) * (t : ℝ) + 1 * (r : ℝ) = _; ring)

omit [Fintype V] in
theorem cutGraphEdgeLevel_edgeParameterPath (edge : (liftedGraph v a).Adj u w) (t r s : unitInterval) :
    cutGraphEdgeLevel v a p edge (edgeParameterPath t r s) =
      (1 - (s : ℝ)) * cutGraphEdgeLevel v a p edge t + (s : ℝ) * cutGraphEdgeLevel v a p edge r := by
  classical
  have parameter : (edgeParameterPath t r s : ℝ) =
      (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (r : ℝ) := rfl
  simp only [cutGraphEdgeLevel,parameter]
  split_ifs <;> ring

omit [Fintype V] in
theorem cutGraphEdgeLevel_reverse (edge : (liftedGraph v a).Adj u w) (t : unitInterval) :
    cutGraphEdgeLevel v a p edge.symm (reversedParameter t) = cutGraphEdgeLevel v a p edge t := by
  classical
  by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp [cutGraphEdgeLevel,hu,hw,reversedParameter]

omit [Fintype V] in
theorem cutGraphEdgeLevel_start (edge : (liftedGraph v a).Adj u w) :
    (0 < cutGraphEdgeLevel v a p edge 0 ↔ u ∈ S) ∧
      (cutGraphEdgeLevel v a p edge 0 < 0 ↔ u ∉ S) := by
  classical
  by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
  · simp [cutGraphEdgeLevel,hu,hw]
  · let e : CutEdge v a S := ⟨(u,w),edge,hu,hw⟩
    have pos := (sideParameter_mem (p e).property).1
    simpa [cutGraphEdgeLevel,hu,hw,e] using And.intro pos pos.not_gt
  · let e : CutEdge v a S := ⟨(w,u),edge.symm,hw,hu⟩
    have neg : sideParameter (p e).val - 1 < 0 := sub_neg.mpr (sideParameter_mem (p e).property).2
    simpa [cutGraphEdgeLevel,hu,hw,e] using And.intro neg.not_gt neg
  · simp [cutGraphEdgeLevel,hu,hw]

omit [Fintype V] in
theorem cutGraphEdgeLevel_finish (edge : (liftedGraph v a).Adj u w) :
    (0 < cutGraphEdgeLevel v a p edge 1 ↔ w ∈ S) ∧
      (cutGraphEdgeLevel v a p edge 1 < 0 ↔ w ∉ S) := by
  rw [← cutGraphEdgeLevel_reverse]
  have h : reversedParameter (1 : unitInterval) = 0 := Subtype.ext (by norm_num [reversedParameter])
  rw [h]
  exact cutGraphEdgeLevel_start v a p edge.symm

theorem liftedEdgePoint_coord (edge : (liftedGraph v a).Adj u w) (t : unitInterval) (i : V) :
    (liftedEdgePoint v a edge t).1.val i =
      (1 - (t : ℝ)) * (vertex K u.1).val i + (t : ℝ) * (vertex K w.1).val i := by
  rw [← liftedEdgePoint_eq_realization]
  exact graphEdgeParameter_coord v a edge t i

theorem liftedEdgePoint_reverse (edge : (liftedGraph v a).Adj u w) (t : unitInterval) :
    liftedEdgePoint v a edge.symm (reversedParameter t) = liftedEdgePoint v a edge t := by
  let c := liftedGraphEdgeCell v a edge.symm
  let d := liftedGraphEdgeCell v a edge
  have base : c.base = d.base := Subtype.ext (Finset.pair_comm _ _)
  have cin := (liftedGraphEdgeCell_ends v a edge.symm).2
  have din := (liftedGraphEdgeCell_ends v a edge).1
  have eq : c = d := LiftedCell.eq_of_base_and_sheet base cin.member din.member (cin.sheet.trans din.sheet.symm)
  have inc : c.Incidence d := by rw [eq]; exact ⟨fun _ h => h,fun _ => rfl⟩
  rw [← liftedEdgePoint_eq_realization,← liftedEdgePoint_eq_realization]
  apply LiftedCell.realization_incidence (by decide) (by decide) inc
  funext i
  rw [graphEdgeParameter_coord,graphEdgeParameter_coord]
  dsimp [reversedParameter]
  ring

theorem cutGraphEdgeLevel_eq_zero_iff (edge : (liftedGraph v a).Adj u w) (t : unitInterval) :
    cutGraphEdgeLevel v a p edge t = 0 ↔ liftedEdgePoint v a edge t ∈ cutGeodesicTrace v a p := by
  classical
  have direct {x y : V × Geometry.Schreier.Vertex a} (adj : (liftedGraph v a).Adj x y)
      (hx : x ∈ S) (hy : y ∉ S) (r : unitInterval) :
      cutGraphEdgeLevel v a p adj r = 0 ↔ liftedEdgePoint v a adj r ∈ cutGeodesicTrace v a p := by
    let e : CutEdge v a S := ⟨(x,y),adj,hx,hy⟩
    rw [liftedEdgePoint_mem_cutGeodesicTrace_iff v a p e]
    simp only [cutGraphEdgeLevel,dite_eq_left hx,dite_eq_right hy,sub_eq_zero]
    exact eq_comm
  by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
  · exact iff_of_false (by simp [cutGraphEdgeLevel,hu,hw])
      (liftedEdgePoint_not_mem_cutGeodesicTrace v a p edge (iff_of_true hu hw) t)
  · exact direct edge hu hw t
  · rw [← cutGraphEdgeLevel_reverse,← liftedEdgePoint_reverse]
    exact direct edge.symm hw hu _
  · exact iff_of_false (by simp [cutGraphEdgeLevel,hu,hw])
      (liftedEdgePoint_not_mem_cutGeodesicTrace v a p edge (iff_of_false hu hw) t)

/-- The signs read on a directed edge of a triangle agree with the
standalone edge chart, whichever orientation was used. -/
theorem cutFaceLevel_sign_eq_cutGraphEdgeLevel {f : CoverCell v a 3} {i j : f.base.val}
    (edge : (liftedGraph v a).Adj (liftedCellVertex v a f i) (liftedCellVertex v a f j)) (t : unitInterval) :
    let h := cutFaceLevel v a p f (simplexPath (faceVertex (K := K) i.property) (faceVertex (K := K) j.property) t)
    (0 < h ↔ 0 < cutGraphEdgeLevel v a p edge t) ∧ (h < 0 ↔ cutGraphEdgeLevel v a p edge t < 0) := by
  classical
  have directed {k l : f.base.val} (e : (liftedGraph v a).Adj (liftedCellVertex v a f k) (liftedCellVertex v a f l))
      (hk : liftedCellVertex v a f k ∈ S) (hl : liftedCellVertex v a f l ∉ S) (r : unitInterval) :
      let h := cutFaceLevel v a p f (simplexPath (faceVertex (K := K) k.property) (faceVertex (K := K) l.property) r)
      (0 < h ↔ 0 < cutGraphEdgeLevel v a p e r) ∧ (h < 0 ↔ cutGraphEdgeLevel v a p e r < 0) := by
    have signs := cutFaceLevel_on_cutEdge v a p (faceCrossingEdge_incident v a S hk hl) rfl rfl r
    simp [cutGraphEdgeLevel,hk,hl,sub_pos,sub_neg,faceCrossingEdge] at signs ⊢
    exact signs
  by_cases hi : liftedCellVertex v a f i ∈ S <;> by_cases hj : liftedCellVertex v a f j ∈ S
  · have h := cutFaceLevel_on_uniform_edge v a p (i := i) (j := j) (iff_of_true hi hj) t
    simpa [cutGraphEdgeLevel,hi,hj,show ¬ (1 : ℝ) < 0 by norm_num] using h
  · exact directed edge hi hj t
  · have h := directed edge.symm hj hi (reversedParameter t)
    dsimp only at h
    rwa [simplexPath_reverse,cutGraphEdgeLevel_reverse] at h
  · have h := cutFaceLevel_on_uniform_edge v a p (i := i) (j := j) (iff_of_false hi hj) t
    simpa [cutGraphEdgeLevel,hi,hj,show ¬ (1 : ℝ) < 0 by norm_num] using h

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGraphEdgeLevel_eq_zero_iff
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_sign_eq_cutGraphEdgeLevel
