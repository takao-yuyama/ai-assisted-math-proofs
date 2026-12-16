import WellNestedWordProblem.AnnulusSplitting.PositionedCutEdge

/-! The sign of a positioned cut is compatible with the inclusion of a
closed edge into either of the lifted triangles sharing it. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutFaceGluing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a S → EdgePosition)

def reversedParameter (t : unitInterval) : unitInterval :=
  ⟨1 - (t : ℝ),sub_nonneg.mpr t.property.2,by linarith [t.property.1]⟩

omit [DecidableEq V] in
theorem simplexPath_reverse {cell : Finset V} (x y : simplex cell) (t : unitInterval) :
    simplexPath y x (reversedParameter t) = simplexPath x y t := by
  apply Subtype.ext
  rw [simplexPath_val,simplexPath_val,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,reversedParameter,sub_sub_cancel]
  ring

/-- If the two vertices of an edge have one colour, the face level has
that same sign everywhere along the closed edge. -/
theorem cutFaceLevel_on_uniform_edge {f : CoverCell v a 3} {i j : f.base.val}
    (same : liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f j ∈ S) (t : unitInterval) :
    let h := cutFaceLevel v a p f (simplexPath (faceVertex (K := K) i.property)
      (faceVertex (K := K) j.property) t)
    (0 < h ↔ liftedCellVertex v a f i ∈ S) ∧ (h < 0 ↔ liftedCellVertex v a f i ∉ S) := by
  classical
  dsimp only
  rw [cutFaceLevel_simplexPath]
  let x := cutFaceLevel v a p f (faceVertex (K := K) i.property)
  let y := cutFaceLevel v a p f (faceVertex (K := K) j.property)
  change (0 < (1 - (t : ℝ)) * x + (t : ℝ) * y ↔ _) ∧
    ((1 - (t : ℝ)) * x + (t : ℝ) * y < 0 ↔ _)
  have positive {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < (1 - (t : ℝ)) * r + (t : ℝ) * s := by
    rcases t.property.1.eq_or_lt with eq | interior
    · simpa [← eq] using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hr.le) (mul_pos interior hs)
  by_cases hi : liftedCellVertex v a f i ∈ S
  · have h := positive ((cutFaceLevel_vertex v a p f i).1.mpr hi)
      ((cutFaceLevel_vertex v a p f j).1.mpr (same.mp hi))
    exact ⟨iff_of_true h hi,iff_of_false h.not_gt (not_not_intro hi)⟩
  · have h := positive (neg_pos.mpr ((cutFaceLevel_vertex v a p f i).2.mpr hi))
      (neg_pos.mpr ((cutFaceLevel_vertex v a p f j).2.mpr (mt same.mpr hi)))
    have negative : (1 - (t : ℝ)) * x + (t : ℝ) * y < 0 := by linarith only [h]
    exact ⟨iff_of_false negative.not_gt hi,iff_of_true negative hi⟩

private theorem cutFaceLevel_sign_eq_on_directed_edge {f g : CoverCell v a 3}
    {i j : f.base.val} {k l : g.base.val}
    (first : liftedCellVertex v a f i = liftedCellVertex v a g k)
    (last : liftedCellVertex v a f j = liftedCellVertex v a g l)
    (inside : liftedCellVertex v a f i ∈ S) (outside : liftedCellVertex v a f j ∉ S) (t : unitInterval) :
    let x := cutFaceLevel v a p f (simplexPath (faceVertex (K := K) i.property)
      (faceVertex (K := K) j.property) t)
    let y := cutFaceLevel v a p g (simplexPath (faceVertex (K := K) k.property)
      (faceVertex (K := K) l.property) t)
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  let e := faceCrossingEdge v a S inside outside
  have ef := faceCrossingEdge_incident v a S inside outside
  have eg : (cutEdgeCell v a S e).Incidence g :=
    (cutEdgeCell_incident_iff v a S).mpr ⟨k,l,first.symm,last.symm⟩
  have left := cutFaceLevel_on_cutEdge v a p ef rfl rfl t
  have right := cutFaceLevel_on_cutEdge v a p eg first.symm last.symm t
  exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩

/-- Two incident triangles give identical signs on their shared edge,
including when the edge itself does not cross the cut. -/
theorem cutFaceLevel_sign_eq_on_shared_edge {f g : CoverCell v a 3} {i j : f.base.val} {k l : g.base.val}
    (first : liftedCellVertex v a f i = liftedCellVertex v a g k)
    (last : liftedCellVertex v a f j = liftedCellVertex v a g l) (t : unitInterval) :
    let x := cutFaceLevel v a p f (simplexPath (faceVertex (K := K) i.property)
      (faceVertex (K := K) j.property) t)
    let y := cutFaceLevel v a p g (simplexPath (faceVertex (K := K) k.property)
      (faceVertex (K := K) l.property) t)
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  classical
  by_cases same : liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f j ∈ S
  · have same' : liftedCellVertex v a g k ∈ S ↔ liftedCellVertex v a g l ∈ S := by rwa [first,last] at same
    have left := cutFaceLevel_on_uniform_edge v a p same t
    have right := cutFaceLevel_on_uniform_edge v a p same' t
    rw [first] at left
    exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
  · by_cases hi : liftedCellVertex v a f i ∈ S
    · exact cutFaceLevel_sign_eq_on_directed_edge v a p first last hi (fun hj => same (iff_of_true hi hj)) t
    · have hj : liftedCellVertex v a f j ∈ S := by
        by_contra out
        exact same (iff_of_false hi out)
      have reversed := cutFaceLevel_sign_eq_on_directed_edge v a p last first hj hi (reversedParameter t)
      dsimp only at reversed
      rw [simplexPath_reverse,simplexPath_reverse] at reversed
      exact reversed

theorem simplex_eq_vertex_of_supported {cell : Finset V} (x : simplex cell) {i : V} (hi : i ∈ cell)
    (off : ∀ j, j ≠ i → x.val j = 0) : x = faceVertex (K := K) hi := by
  have total := x.property.2.1
  rw [Finset.sum_eq_single i (fun j _ hj => off j hj) (fun h => (h (Finset.mem_univ _)).elim)] at total
  apply Subtype.ext
  funext j
  by_cases eq : j = i
  · subst j
    exact total.trans (vertex_coordinate_self (K := K) i).symm
  · change x.val j = (vertex K i).val j
    simp [off j eq,vertex,eq]

theorem simplex_eq_path_of_supported {cell : Finset V} (x : simplex cell)
    {i j : V} (hi : i ∈ cell) (hj : j ∈ cell) (different : i ≠ j)
    (off : ∀ k ∉ ({i,j} : Finset V), x.val k = 0) (t : unitInterval) (last : (t : ℝ) = x.val j) :
    x = simplexPath (faceVertex (K := K) hi) (faceVertex (K := K) hj) t := by
  have sum : x.val i + x.val j = 1 := by
    have total := x.property.2.1
    rwa [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset V)) (fun k _ hk => off k hk),
      Finset.sum_pair different] at total
  apply Subtype.ext
  rw [simplexPath_val,AffineMap.lineMap_apply_module]
  funext k
  change x.val k = (1 - (t : ℝ)) * (vertex K i).val k + (t : ℝ) * (vertex K j).val k
  by_cases ik : k = i
  · subst k
    have zero : (vertex K j).val i = 0 := by simp [vertex,different]
    rw [vertex_coordinate_self,zero,last]
    linarith only [sum]
  by_cases jk : k = j
  · subst k
    simp [vertex,ik,last]
  · simp [vertex,ik,jk,off k (by simp [ik,jk])]

/-- The signs of the cut levels agree wherever two closed lifted
triangles give charts of the same point. -/
theorem cutFaceLevel_sign_eq_of_realization_eq {f g : CoverCell v a 3}
    {x : simplex f.base.val} {y : simplex g.base.val}
    (same : f.realization (by decide) x = g.realization (by decide) y) :
    (0 < cutFaceLevel v a p f x ↔ 0 < cutFaceLevel v a p g y) ∧
      (cutFaceLevel v a p f x < 0 ↔ cutFaceLevel v a p g y < 0) := by
  classical
  let z := f.realization (by decide) x
  let support := positiveSupport v a z
  have onSupport := point_mem_supportSimplex v a z
  have located {c : CoverCell v a 3} {q : simplex c.base.val} (hit : c.realization (by decide) q = z) :
      support ⊆ c.base.val := by
    intro i hi
    have active := (mem_positiveSupport v a).mp hi
    rw [← hit] at active
    exact mem_face_of_openStar active q.property
  have fromF := located (c := f) (q := x) rfl
  have fromG := located same.symm
  have vertexAtSupport {c : CoverCell v a 3} {q : simplex c.base.val} (hit : c.realization (by decide) q = z)
      {i : V} (hi : i ∈ support) :
      liftedCellVertex v a c ⟨i,located hit hi⟩ = vertexAt v a z i := by
    have sheet := c.sheetAt_realization (by decide) q ⟨i,located hit hi⟩
    rw [hit] at sheet
    exact Prod.ext rfl sheet.symm
  obtain ⟨root,positive⟩ := exists_positive K z.1
  have rootMem : root ∈ support := (mem_positiveSupport v a).mpr positive
  have nonzero : 0 < support.card := Finset.card_pos.mpr ⟨root,rootMem⟩
  have bound := Finset.card_le_card fromF
  rw [f.base.property.2] at bound
  have cases : support.card = 1 ∨ support.card = 2 ∨ support.card = 3 := by omega
  have coords : x.val = y.val := congrArg (fun q : CosetCover v a => q.1.val) same
  rcases cases with one | two | three
  · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
    have hi : i ∈ support := by simp [eq]
    let iF : f.base.val := ⟨i,fromF hi⟩
    let iG : g.base.val := ⟨i,fromG hi⟩
    have off (j : V) (h : j ≠ i) : x.val j = 0 :=
      onSupport.2.2 j (show j ∉ support from by simpa only [eq,Finset.mem_singleton] using h)
    have hx := simplex_eq_vertex_of_supported (K := K) x iF.property off
    have hy := simplex_eq_vertex_of_supported (K := K) y iG.property (fun k hk => coords ▸ off k hk)
    have colour : liftedCellVertex v a f iF = liftedCellVertex v a g iG :=
      (vertexAtSupport (q := x) rfl hi).trans (vertexAtSupport same.symm hi).symm
    rw [hx,hy]
    have sf := cutFaceLevel_vertex v a p f iF
    have sg := cutFaceLevel_vertex v a p g iG
    rw [colour] at sf
    exact ⟨sf.1.trans sg.1.symm,sf.2.trans sg.2.symm⟩
  · obtain ⟨i,j,different,eq⟩ := Finset.card_eq_two.mp two
    have hi : i ∈ support := by simp [eq]
    have hj : j ∈ support := by simp [eq]
    let iF : f.base.val := ⟨i,fromF hi⟩
    let jF : f.base.val := ⟨j,fromF hj⟩
    let iG : g.base.val := ⟨i,fromG hi⟩
    let jG : g.base.val := ⟨j,fromG hj⟩
    have off (k : V) (hk : k ∉ ({i,j} : Finset V)) : z.1.val k = 0 :=
      onSupport.2.2 k (show k ∉ support from by rw [eq]; exact hk)
    have total := z.1.property.2.1
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset V)) (fun k _ hk => off k hk),
      Finset.sum_pair different] at total
    let t : unitInterval := ⟨z.1.val j,z.1.property.1 j,by linarith [z.1.property.1 i]⟩
    have hx := simplex_eq_path_of_supported (K := K) x iF.property jF.property different off t rfl
    have hy := simplex_eq_path_of_supported (K := K) y iG.property jG.property different
      (fun k hk => coords ▸ off k hk) t (congrFun coords j)
    rw [hx,hy]
    exact cutFaceLevel_sign_eq_on_shared_edge v a p
      ((vertexAtSupport (q := x) rfl hi).trans (vertexAtSupport same.symm hi).symm)
      ((vertexAtSupport (q := x) rfl hj).trans (vertexAtSupport same.symm hj).symm) t
  · have sf : support = f.base.val := Finset.eq_of_subset_of_card_le fromF (by rw [three,f.base.property.2])
    have sg : support = g.base.val := Finset.eq_of_subset_of_card_le fromG (by rw [three,g.base.property.2])
    have sheet := congrArg Prod.snd
      ((vertexAtSupport (q := x) rfl rootMem).trans (vertexAtSupport same.symm rootMem).symm)
    have eq : f = g := LiftedCell.eq_of_base_and_sheet (Subtype.ext (sf.symm.trans sg))
      (fromF rootMem) (fromG rootMem) sheet
    subst g
    cases (Subtype.ext coords : x = y)
    exact ⟨Iff.rfl,Iff.rfl⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_sign_eq_on_shared_edge
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_sign_eq_of_realization_eq
