import WellNestedWordProblem.AnnulusSplitting.SideCharts

/-! Straight segments in the lifted charts. A chart contains a point
whenever it contains all of the point's active lifted vertices. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusChartSegments {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

private theorem exists_realization_of_has_active {k : ℕ} (f : CoverCell v a k) (hk : 0 < k)
    {z : CosetCover v a} (has : ∀ u, activeVertex v a z u → f.HasVertex u) :
    ∃ q : simplex f.base.val, f.realization hk q = z := by
  have inCell (i : V) (hi : 0 < z.1.val i) : f.HasVertex (vertexAt v a z i) :=
    has _ (activeVertex_at v a hi)
  have supported : z.1.val ∈ simplex f.base.val :=
    ⟨z.1.property.1,z.1.property.2.1,fun i hi =>
      le_antisymm (le_of_not_gt (fun h => hi (inCell i h).member)) (z.1.property.1 i)⟩
  let q : simplex f.base.val := ⟨z.1.val,supported⟩
  obtain ⟨i,hi⟩ := exists_positive K z.1
  have inFace := inCell i hi
  exact ⟨q,v.eq_of_base_and_sheet (i := i) hi rfl
    ((f.sheetAt_realization hk q ⟨i,inFace.member⟩).trans inFace.sheet)⟩

namespace CutChart

theorem mem_range_of_has_active (c : CutChart v a) {z : CosetCover v a}
    (has : ∀ u, activeVertex v a z u → c.HasVertex u) : z ∈ range c.realize := by
  cases c with
  | vertex x =>
    have names (i : V) (hi : 0 < z.1.val i) : vertexAt v a z i = x :=
      has _ (activeVertex_at v a hi)
    obtain ⟨i,hi⟩ := exists_positive K z.1
    have i_eq : i = x.1 := congrArg Prod.fst (names i hi)
    have positive : 0 < z.1.val x.1 := i_eq ▸ hi
    have support : positiveSupport v a z = {x.1} := by
      ext j
      rw [mem_positiveSupport,Finset.mem_singleton]
      exact ⟨fun pos => congrArg Prod.fst (names j pos),fun eq => eq.symm ▸ positive⟩
    have sheet : v.sheetAt z x.1 = x.2 := congrArg Prod.snd (names x.1 positive)
    refine ⟨(),?_⟩
    exact (congrArg (fun s => (fiberAtVertex v a x.1 s).val) sheet.symm).trans
      (vertexPoint_of_support_singleton v a support).symm
  | @edge u w adj =>
    let f := liftedGraphEdgeCell v a adj
    obtain ⟨first,last⟩ := liftedGraphEdgeCell_ends v a adj
    obtain ⟨q,eq⟩ := exists_realization_of_has_active f (by decide) (fun i hi => by
      rcases (show i = u ∨ i = w from has i hi) with rfl | rfl
      · exact first
      · exact last)
    let t : unitInterval := ⟨q.val w.1,q.property.1 _,by
      calc
        q.val w.1 ≤ ∑ j : V, q.val j :=
          Finset.single_le_sum (fun j _ => q.property.1 j) (Finset.mem_univ _)
        _ = 1 := q.property.2.1⟩
    have param : q = graphEdgeParameter v a adj t :=
      simplex_eq_path_of_supported q first.member last.member adj.1.1 (fun _ h => q.property.2.2 _ h) t rfl
    refine ⟨t,?_⟩
    change liftedEdgePoint v a adj t = z
    rw [←liftedEdgePoint_eq_realization,←param]
    exact eq
  | face f => exact exists_realization_of_has_active f (by decide) has

theorem active_of_hasVertex (c : CutChart v a) (q : c.Param) {u : V × Geometry.Schreier.Vertex a}
    (member : c.HasVertex u) (pos : 0 < (c.realize q).1.val u.1) :
    activeVertex v a (c.realize q) u := by
  cases c with
  | vertex x =>
    change u = x at member
    subst u
    have h := activeVertex_at v a pos
    exact (congrArg (activeVertex v a ((CutChart.vertex x).realize q))
      (activeVertex_at_liftedVertex v a h)).mp h
  | @edge x y adj =>
    change unitInterval at q
    change activeVertex v a (liftedEdgePoint v a adj q) u
    rw [←liftedEdgePoint_eq_realization]
    obtain ⟨first,last⟩ := liftedGraphEdgeCell_ends v a adj
    have inCell : (liftedGraphEdgeCell v a adj).HasVertex u := by
      rcases (show u = x ∨ u = y from member) with rfl | rfl
      · exact first
      · exact last
    change 0 < (liftedEdgePoint v a adj q).1.val u.1 at pos
    rw [←liftedEdgePoint_eq_realization] at pos
    exact ⟨pos,
      ((liftedGraphEdgeCell v a adj).sheetAt_realization (by decide) _ ⟨u.1,inCell.member⟩).trans inCell.sheet⟩
  | face f =>
    exact ⟨pos,(f.sheetAt_realization (by decide) q ⟨u.1,member.member⟩).trans member.sheet⟩

/-- The affine segment in the parameter space of a lifted chart. -/
def parameterPath : (c : CutChart v a) → (q r : c.Param) → Path q r
  | .vertex _, (), () => Path.refl ()
  | .edge _, q, r => edgeParameterPath q r
  | .face _, q, r => simplexPath q r

theorem parameterPath_coord (c : CutChart v a) (q r : c.Param) (t : unitInterval) (i : V) :
    (c.realize (c.parameterPath q r t)).1.val i =
      (1-(t : ℝ)) * (c.realize q).1.val i + (t : ℝ) * (c.realize r).1.val i := by
  cases c with
  | vertex x =>
    cases q
    cases r
    change ((fiberAtVertex v a x.1 x.2).val).1.val i =
      (1-(t : ℝ)) * ((fiberAtVertex v a x.1 x.2).val).1.val i +
        (t : ℝ) * ((fiberAtVertex v a x.1 x.2).val).1.val i
    ring
  | edge adj =>
    change unitInterval at q r
    change (liftedEdgePoint v a adj (edgeParameterPath q r t)).1.val i =
      (1-(t : ℝ)) * (liftedEdgePoint v a adj q).1.val i + (t : ℝ) * (liftedEdgePoint v a adj r).1.val i
    simp only [liftedEdgePoint_coord]
    have value : (edgeParameterPath q r t : ℝ) = (1-(t : ℝ)) * (q : ℝ) + (t : ℝ) * (r : ℝ) := rfl
    rw [value]
    ring
  | face f =>
    change simplex f.base.val at q r
    change (simplexPath q r t).val i = (1-(t : ℝ)) * q.val i + (t : ℝ) * r.val i
    rw [simplexPath_val,AffineMap.lineMap_apply_module]
    rfl

theorem parameterPath_level {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)
    (c : CutChart v a) (q r : c.Param) (t : unitInterval) :
    c.level p (c.parameterPath q r t) = (1-(t : ℝ)) * c.level p q + (t : ℝ) * c.level p r := by
  cases c with
  | vertex x =>
    cases q
    cases r
    classical
    change (if x ∈ S then 1 else -1 : ℝ) =
      (1-(t : ℝ)) * (if x ∈ S then 1 else -1) + (t : ℝ) * (if x ∈ S then 1 else -1)
    ring
  | edge adj => exact cutGraphEdgeLevel_edgeParameterPath v a p adj q r t
  | face f => exact cutFaceLevel_simplexPath v a p f q r t

theorem active_parameterPath_of_active_endpoints (c : CutChart v a) {q r : c.Param} {u : V × Geometry.Schreier.Vertex a}
    (hq : activeVertex v a (c.realize q) u) (hr : activeVertex v a (c.realize r) u) (t : unitInterval) :
    activeVertex v a (c.realize (c.parameterPath q r t)) u := by
  apply c.active_of_hasVertex _ (hasVertex_of_active hq)
  rw [c.parameterPath_coord]
  exact convex_Ioi 0 hq.1 hr.1 (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem active_endpoint_of_active_parameterPath (c : CutChart v a) {q r : c.Param} {u : V × Geometry.Schreier.Vertex a}
    {t : unitInterval} (h : activeVertex v a (c.realize (c.parameterPath q r t)) u) :
    activeVertex v a (c.realize q) u ∨ activeVertex v a (c.realize r) u := by
  have member := hasVertex_of_active h
  by_cases pos : 0 < (c.realize q).1.val u.1
  · exact Or.inl (c.active_of_hasVertex _ member pos)
  apply Or.inr (c.active_of_hasVertex _ member ?_)
  have value : 0 < (c.realize (c.parameterPath q r t)).1.val u.1 := h.1
  rw [c.parameterPath_coord] at value
  by_contra! other
  exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) (le_of_not_gt pos))
    (mul_nonpos_of_nonneg_of_nonpos t.property.1 other)).not_gt value

end CutChart

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.CutChart.mem_range_of_has_active
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.CutChart.parameterPath_coord
