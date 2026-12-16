import WellNestedWordProblem.AnnulusSplitting.GeodesicSideComponents
import Mathlib.Analysis.Normed.Module.Convex

/-! Small neighbourhoods in a lifted open star have paths to a point
with smaller support. The paths can be restricted to either side of a
positioned cut. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLocalSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)

private def chartPatch (u : V × Geometry.Schreier.Vertex a) (D : Set (V → ℝ)) : Set (CosetCover v a) :=
  {y | activeVertex v a y u ∧ y.1.val ∈ D}

private theorem isOpen_chartPatch {u : V × Geometry.Schreier.Vertex a} {D : Set (V → ℝ)}
    (openD : IsOpen D) : IsOpen (chartPatch v a u D) :=
  (isOpen_activeVertex v a u).inter (openD.preimage
    (continuous_subtype_val.comp (v.core (A := Geometry.Schreier.Vertex a)).continuous_proj))

private theorem exists_chartPatch (x : CosetCover v a)
    {W : Set (CosetCover v a)} (openW : IsOpen W) (hx : x ∈ W) :
    ∃ (u : V × Geometry.Schreier.Vertex a) (D : Set (V → ℝ)), IsOpen D ∧ Convex ℝ D ∧
      x ∈ chartPatch v a u D ∧ chartPatch v a u D ⊆ W ∧
      ∀ y ∈ chartPatch v a u D, ∀ k, activeVertex v a x k → activeVertex v a y k := by
  let stars : Set (CosetCover v a) :=
    ⋂ i : positiveSupport v a x, {z | activeVertex v a z (vertexAt v a x i)}
  have openStars : IsOpen stars := isOpen_iInter_of_finite (fun i => isOpen_activeVertex v a (vertexAt v a x i))
  have xStars : x ∈ stars :=
    mem_iInter.mpr fun i => activeVertex_at v a ((mem_positiveSupport v a).mp i.property)
  obtain ⟨i,hi⟩ := exists_positive K x.1
  let u := vertexAt v a x i
  let e := ((v.core (A := Geometry.Schreier.Vertex a)).localTriv i).toOpenPartialHomeomorph
  let target := (fun y : Carrier K => (y,u.2)) ⁻¹' (e.target ∩ e.symm ⁻¹' (W ∩ stars))
  have openTarget : IsOpen target :=
    (e.symm.isOpen_inter_preimage (openW.inter openStars)).preimage (continuous_id.prodMk continuous_const)
  have hxTarget : x.1 ∈ target := ⟨e.map_source hi,by
    change e.symm (e x) ∈ W ∩ stars
    rw [e.left_inv hi]
    exact ⟨hx,xStars⟩⟩
  obtain ⟨O,openO,eq⟩ := isOpen_induced_iff.mp openTarget
  have hO : x.1.val ∈ O := by
    change x.1 ∈ (Subtype.val : Carrier K → (V → ℝ)) ⁻¹' O
    rwa [eq]
  obtain ⟨ε,positive,within⟩ := Metric.isOpen_iff.mp openO _ hO
  have sub (y : CosetCover v a) (hy : y ∈ chartPatch v a u (Metric.ball x.1.val ε)) :
      y ∈ W ∩ stars := by
    have mem : y.1 ∈ target := eq ▸ within hy.2
    have lifted := mem.2
    change e.symm (y.1,u.2) ∈ W ∩ stars at lifted
    have point : e y = (y.1,u.2) := Prod.ext rfl hy.1.2
    rwa [←point,e.left_inv hy.1.1] at lifted
  refine ⟨u,Metric.ball x.1.val ε,Metric.isOpen_ball,convex_ball ..,
    ⟨activeVertex_at v a hi,Metric.mem_ball_self positive⟩,?_,?_⟩
  · exact fun y hy => (sub y hy).1
  · intro y hy k active
    rw [activeVertex_eq_at v a active]
    exact mem_iInter.mp (sub y hy).2 ⟨k.1,(mem_positiveSupport v a).mpr active.1⟩

private theorem exists_common_chart (dim : ∀ F ∈ K.faces, F.card ≤ 3) {x y : CosetCover v a}
    (small : ∀ z, activeVertex v a x z → activeVertex v a y z) :
    ∃ (c : CutChart v a) (q r : c.Param), c.realize q = x ∧ c.realize r = y := by
  obtain ⟨c,r,hr⟩ := exists_cutChart_realization v a dim y
  obtain ⟨q,hq⟩ := c.mem_range_of_has_active (fun z hz =>
    CutChart.hasVertex_of_active (t := r) (hr.symm ▸ small z hz))
  exact ⟨c,q,r,hq,hr⟩

private theorem realize_parameterPath_mem_chartPatch {u : V × Geometry.Schreier.Vertex a} {D : Set (V → ℝ)}
    (convex : Convex ℝ D) {c : CutChart v a} {q r : c.Param}
    (hq : c.realize q ∈ chartPatch v a u D) (hr : c.realize r ∈ chartPatch v a u D) (t : unitInterval) :
    c.realize (c.parameterPath q r t) ∈ chartPatch v a u D := by
  refine ⟨c.active_parameterPath_of_active_endpoints hq.1 hr.1 t,?_⟩
  have coords : (c.realize (c.parameterPath q r t)).1.val =
      (1-(t : ℝ)) • (c.realize q).1.val + (t : ℝ) • (c.realize r).1.val :=
    funext (c.parameterPath_coord q r t)
  rw [coords]
  exact convex hq.2 hr.2 (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

/-- The cover has a basis of path-connected open neighbourhoods. -/
theorem exists_isOpen_isPathConnected_cover_subset (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {x : CosetCover v a} {W : Set (CosetCover v a)} (openW : IsOpen W) (hx : x ∈ W) :
    ∃ U ⊆ W, IsOpen U ∧ x ∈ U ∧ IsPathConnected U := by
  obtain ⟨u,D,openD,convex,xIn,sub,support⟩ := exists_chartPatch v a x openW hx
  refine ⟨_,sub,isOpen_chartPatch v a openD,xIn,x,xIn,?_⟩
  intro y hy
  obtain ⟨c,q,r,hq,hr⟩ := exists_common_chart v a dim (support y hy)
  rw [←hq,←hr]
  exact ⟨(c.parameterPath q r).map c.realize.continuous,fun t =>
    realize_parameterPath_mem_chartPatch v a convex (hq ▸ xIn) (hr ▸ hy) t⟩

variable {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)

private theorem mem_closure_side_with_smaller_support (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (inside : Bool) {x : CosetCover v a} (hx : x ∈ cutGeodesicTrace v a p) :
    x ∈ closure {y | y ∈ cutGeodesicSide v a p inside ∧
      ∀ u, activeVertex v a y u → activeVertex v a x u} := by
  obtain ⟨e,left,right⟩ := exists_activeEdge_of_mem_cutGeodesicTrace v a p hx
  have sameSide : ∃ u, activeVertex v a x u ∧ u ∈ cutVertexSide a S inside := by
    cases inside
    · exact ⟨e.val.2,right,e.property.2.2⟩
    · exact ⟨e.val.1,left,e.property.2.1⟩
  obtain ⟨u,active,colour⟩ := sameSide
  let y := (fiberAtVertex v a u.1 u.2).val
  have ySupport (j : V × Geometry.Schreier.Vertex a) (hj : activeVertex v a y j) : activeVertex v a x j :=
    (activeVertex_at_liftedVertex v a hj).symm ▸ active
  obtain ⟨c,r,q,hr,hq⟩ := exists_common_chart v a dim ySupport
  have zero : c.level p q = 0 := (c.level_eq_zero_iff p q).mpr (by rwa [hq])
  have sign : onCutSide inside (c.level p r) :=
    (realize_mem_cutGeodesicSide_iff v a p inside c r).mp
      (hr.symm ▸ (vertex_mem_cutGeodesicSide_iff v a p inside u).mpr colour)
  let path := (c.parameterPath q r).map c.realize.continuous
  have maps : MapsTo path.extend (Ioc (0 : ℝ) 1)
      {z | z ∈ cutGeodesicSide v a p inside ∧ ∀ u, activeVertex v a z u → activeVertex v a x u} := by
    intro t ht
    let s : unitInterval := ⟨t,ht.1.le,ht.2⟩
    rw [path.extend_apply s.property]
    refine ⟨(realize_mem_cutGeodesicSide_iff v a p inside c (c.parameterPath q r s)).mpr ?_,?_⟩
    · rw [c.parameterPath_level,zero,mul_zero,zero_add]
      cases inside
      · exact mul_neg_of_pos_of_neg ht.1 sign
      · exact mul_pos ht.1 sign
    · intro j hj
      rcases c.active_endpoint_of_active_parameterPath (q := q) (r := r) (t := s) hj with hit | hit
      · simpa only [hq] using hit
      · exact ySupport j (by simpa only [hr] using hit)
  have limit : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have result := maps.closure path.continuous_extend limit
  rwa [path.extend_zero,show c.realize q = x from hq] at result

/-- A trace point in an open set is approached there from either side. -/
theorem mem_closure_open_inter_cutGeodesicSide (dim : ∀ F ∈ K.faces, F.card ≤ 3) (inside : Bool)
    {x : CosetCover v a} {U : Set (CosetCover v a)} (openU : IsOpen U)
    (hx : x ∈ cutGeodesicTrace v a p) (inU : x ∈ U) :
    x ∈ closure (U ∩ cutGeodesicSide v a p inside) := by
  have approach := mem_closure_side_with_smaller_support v a p dim inside hx
  apply mem_closure_iff.mpr
  intro O openO inO
  obtain ⟨y,⟨hyO,hyU⟩,hySide,_⟩ :=
    mem_closure_iff.mp approach (O ∩ U) (openO.inter openU) ⟨inO,inU⟩
  exact ⟨y,hyO,hyU,hySide⟩

/-- One may shrink an arbitrary open neighbourhood of a trace point so
its intersection with either prescribed open side is path-connected. -/
theorem exists_isOpen_isPathConnected_inter_cutGeodesicSide (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (inside : Bool) {x : CosetCover v a} (hx : x ∈ cutGeodesicTrace v a p)
    {W : Set (CosetCover v a)} (openW : IsOpen W) (inW : x ∈ W) :
    ∃ U ⊆ W, IsOpen U ∧ x ∈ U ∧ IsPathConnected (U ∩ cutGeodesicSide v a p inside) := by
  obtain ⟨u,D,openD,convex,xIn,sub,support⟩ := exists_chartPatch v a x openW inW
  let U := chartPatch v a u D
  have openU : IsOpen U := isOpen_chartPatch v a openD
  obtain ⟨y,yIn,ySide,smaller⟩ := mem_closure_iff.mp
    (mem_closure_side_with_smaller_support v a p dim inside hx) U openU xIn
  refine ⟨U,sub,openU,xIn,y,⟨yIn,ySide⟩,?_⟩
  intro z hz
  obtain ⟨c,q,r,hq,hr⟩ := exists_common_chart v a dim
    (fun j hj => support z hz.1 j (smaller j hj))
  have first := (realize_mem_cutGeodesicSide_iff v a p inside c q).mp (hq.symm ▸ ySide)
  have last := (realize_mem_cutGeodesicSide_iff v a p inside c r).mp (hr.symm ▸ hz.2)
  rw [←hq,←hr]
  refine ⟨(c.parameterPath q r).map c.realize.continuous,fun t => ⟨?_,?_⟩⟩
  · exact realize_parameterPath_mem_chartPatch v a convex (hq.symm ▸ yIn) (hr.symm ▸ hz.1) t
  · apply (realize_mem_cutGeodesicSide_iff v a p inside c (c.parameterPath q r t)).mpr
    rw [c.parameterPath_level]
    exact onCutSide_interpolate inside first last t

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_isOpen_isPathConnected_cover_subset
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_isOpen_isPathConnected_inter_cutGeodesicSide
