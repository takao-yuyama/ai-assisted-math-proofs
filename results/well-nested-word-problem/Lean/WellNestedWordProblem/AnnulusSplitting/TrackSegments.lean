import WellNestedWordProblem.AnnulusSplitting.TrackLevel

/-! Geometric midpoints and the straight segments that join them in a lifted
face. All their realizations use the same chart coordinates as the height. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackSegments : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

private def half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

/-- The midpoint of two vertices, represented in any ambient simplex. -/
def faceMidpoint {cell : Finset V} {i j : V} (hi : i ∈ cell) (hj : j ∈ cell) : simplex cell :=
  simplexPath (faceVertex (K := K) hi) (faceVertex (K := K) hj) half

omit [DecidableEq V] in
theorem faceMidpoint_coord {cell : Finset V} {i j : V} (hi : i ∈ cell) (hj : j ∈ cell) (k : V) :
    (faceMidpoint (K := K) hi hj).val k = ((vertex K i).val k + (vertex K j).val k) / 2 := by
  rw [faceMidpoint, simplexPath_val, AffineMap.lineMap_apply_module]
  change (1 - (1/2 : ℝ)) * (vertex K i).val k + (1/2 : ℝ) * (vertex K j).val k = _
  ring

theorem faceMidpoint_pos_iff {cell : Finset V} {i j : V} (hi : i ∈ cell) (hj : j ∈ cell) (k : V) :
    0 < (faceMidpoint (K := K) hi hj).val k ↔ k = i ∨ k = j := by
  rw [faceMidpoint_coord]
  constructor
  · intro pos
    by_contra! h
    have zi : (vertex K i).val k = 0 := by simp [vertex,h.1]
    have zj : (vertex K j).val k = 0 := by simp [vertex,h.2]
    simp [zi,zj] at pos
  · rintro (rfl | rfl)
    · rw [vertex_coordinate_self]
      have := (vertex K j).property.1 k
      linarith
    · rw [vertex_coordinate_self]
      have := (vertex K i).property.1 k
      linarith

variable {S : Set (V × Geometry.Schreier.Vertex a)}

/-- The point halfway along an actual crossed edge of the coset cover. -/
def cutMidpoint (e : CutEdge v a S) : CosetCover v a :=
  v.liftFace e.property.1.1.2
    (Finset.mem_insert_self e.val.1.1 _) e.val.1.2
    (faceMidpoint (K := K) (i := e.val.1.1) (j := e.val.2.1) (by simp) (by simp))

private theorem activeEdge_lifted_midpoint {cell : Finset V} (face : cell ∈ K.faces)
    (e : CutEdge v a S) (hi : e.val.1.1 ∈ cell) (hj : e.val.2.1 ∈ cell)
    {root : V × Geometry.Schreier.Vertex a} (hr : root.1 ∈ cell) (atEndpoint : root = e.val.1 ∨ root = e.val.2) :
    activeEdge v a S (v.liftFace face hr root.2 (faceMidpoint (K := K) hi hj)) e := by
  have xPos := (faceMidpoint_pos_iff (K := K) hi hj e.val.1.1).mpr (Or.inl rfl)
  have yPos := (faceMidpoint_pos_iff (K := K) hi hj e.val.2.1).mpr (Or.inr rfl)
  refine ⟨⟨xPos,?_⟩,⟨yPos,?_⟩⟩
  · rw [v.sheetAt_liftFace face hr hi]
    rcases atEndpoint with rfl | rfl
    · rw [v.self, Voltage.rightAct_one]
    · exact e.property.1.symm.2
  · rw [v.sheetAt_liftFace face hr hj]
    rcases atEndpoint with rfl | rfl
    · exact e.property.1.2
    · rw [v.self, Voltage.rightAct_one]

theorem cutMidpoint_active (e : CutEdge v a S) : activeEdge v a S (cutMidpoint v a e) e :=
  activeEdge_lifted_midpoint v a e.property.1.1.2 e (by simp) (by simp)
    (root := e.val.1) (by simp) (Or.inl rfl)

theorem cutMidpoint_support (e : CutEdge v a S) :
    positiveSupport v a (cutMidpoint v a e) = {e.val.1.1,e.val.2.1} := by
  ext k
  rw [mem_positiveSupport]
  change 0 < (faceMidpoint (K := K) (cell := {e.val.1.1,e.val.2.1})
    (i := e.val.1.1) (j := e.val.2.1) (by simp) (by simp)).val k ↔
      k ∈ ({e.val.1.1,e.val.2.1} : Finset V)
  rw [faceMidpoint_pos_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem cutMidpoint_injective : Function.Injective (cutMidpoint v a (S := S)) := by
  intro e f eq
  have ef : activeEdge v a S (cutMidpoint v a e) e := cutMidpoint_active v a e
  have ff : activeEdge v a S (cutMidpoint v a e) f := eq.symm ▸ cutMidpoint_active v a f
  have hi := (mem_positiveSupport v a).mpr ff.1.1
  have hj := (mem_positiveSupport v a).mpr ff.2.1
  rw [cutMidpoint_support] at hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have ei : f.val.1 = e.val.1 := by
    rcases hi with h | h
    · exact activeVertex_injective v a ff.1 ef.1 h
    · exact (e.property.2.2 (activeVertex_injective v a ff.1 ef.2 h ▸ f.property.2.1)).elim
  have ej : f.val.2 = e.val.2 := by
    rcases hj with h | h
    · exact (f.property.2.2 ((activeVertex_injective v a ff.2 ef.1 h).symm ▸ e.property.2.1)).elim
    · exact activeVertex_injective v a ff.2 ef.2 h
  exact (Subtype.ext (Prod.ext ei ej)).symm

/-- Lifting the same midpoint from any incident face gives the same point. -/
theorem liftFace_midpoint {cell : Finset V} (face : cell ∈ K.faces)
    (e : CutEdge v a S) (hi : e.val.1.1 ∈ cell) (hj : e.val.2.1 ∈ cell)
    {root : V × Geometry.Schreier.Vertex a} (hr : root.1 ∈ cell) (atEndpoint : root = e.val.1 ∨ root = e.val.2) :
    v.liftFace face hr root.2 (faceMidpoint (K := K) hi hj) = cutMidpoint v a e := by
  have first := (activeEdge_lifted_midpoint v a face e hi hj hr atEndpoint).1
  have second := (cutMidpoint_active v a e).1
  exact v.eq_of_base_and_sheet first.1 rfl (first.2.trans second.2.symm)

theorem cutMidpoint_half (e : CutEdge v a S) : cutMidpoint v a e ∈ halfLevel v a S := by
  let eface := e.property.1.1.2
  have hi : e.val.1.1 ∈ ({e.val.1.1,e.val.2.1} : Finset V) := by simp
  have hj : e.val.2.1 ∈ ({e.val.1.1,e.val.2.1} : Finset V) := by simp
  have eval := v.affineExtension_liftFace_path eface hi e.val.1.2
    (fun x => (cutValue S x : ℝ)) (faceVertex (K := K) hi) (faceVertex (K := K) hj) half
  rw [v.liftFace_vertex eface hi hi, v.liftFace_vertex eface hi hj,
    v.self, Voltage.rightAct_one, v.affineExtension_vertex, v.affineExtension_vertex] at eval
  have arriving : Voltage.rightAct (A := Geometry.Schreier.Vertex a) (v.value e.val.1.1 e.val.2.1) e.val.1.2 =
      e.val.2.2 := e.property.1.2
  rw [arriving] at eval
  change height v a S (cutMidpoint v a e) = 1/2
  change v.affineExtension (fun p => (cutValue S p : ℝ))
    (v.liftFace eface hi e.val.1.2 (simplexPath (faceVertex (K := K) hi) (faceVertex (K := K) hj) half)) = _
  rw [eval]
  norm_num [half, cutValue, e.property.2.1, e.property.2.2]

omit [DecidableEq V] in
private theorem simplexPath_pos_left {cell : Finset V} (x y : simplex cell) {i : V}
    (hx : 0 < x.val i) {t : unitInterval} (before : t ≠ 1) :
    0 < (simplexPath x y t).val i := by
  rw [simplexPath_val, AffineMap.lineMap_apply_module]
  change 0 < (1 - (t : ℝ)) * x.val i + (t : ℝ) * y.val i
  have lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
    (fun h => before (Subtype.ext h))
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) hx)
    (mul_nonneg t.property.1 (y.property.1 i))

private theorem lifted_path_half {cell : Finset V} (face : cell ∈ K.faces) {root : V}
    (hr : root ∈ cell) (s : Geometry.Schreier.Vertex a) (x y : simplex cell)
    (hx : v.liftFace face hr s x ∈ halfLevel v a S) (hy : v.liftFace face hr s y ∈ halfLevel v a S)
    (t : unitInterval) : v.liftFace face hr s (simplexPath x y t) ∈ halfLevel v a S := by
  change height v a S (v.liftFace face hr s x) = 1/2 at hx
  change height v a S (v.liftFace face hr s y) = 1/2 at hy
  have eval := v.affineExtension_liftFace_path face hr s (fun p => (cutValue S p : ℝ)) x y t
  change height v a S (v.liftFace face hr s (simplexPath x y t)) = 1/2
  change height v a S (v.liftFace face hr s (simplexPath x y t)) =
    (1 - (t : ℝ)) * height v a S (v.liftFace face hr s x) +
      (t : ℝ) * height v a S (v.liftFace face hr s y) at eval
  rw [eval,hx,hy]
  ring

private theorem lifted_path_active_before_end {cell : Finset V} (face : cell ∈ K.faces) {root : V}
    (hr : root ∈ cell) (s : Geometry.Schreier.Vertex a) (x y : simplex cell)
    {e : CutEdge v a S} (hx : activeEdge v a S (v.liftFace face hr s x) e)
    {t : unitInterval} (before : t ≠ 1) :
    activeEdge v a S (v.liftFace face hr s (simplexPath x y t)) e := by
  have active {z : V × Geometry.Schreier.Vertex a} (hz : activeVertex v a (v.liftFace face hr s x) z) :
      activeVertex v a (v.liftFace face hr s (simplexPath x y t)) z := by
    have h : 0 < x.val z.1 := hz.1
    have zcell : z.1 ∈ cell := mem_face_of_openStar hz.1 x.property
    refine ⟨simplexPath_pos_left x y h before, ?_⟩
    rw [v.sheetAt_liftFace face hr zcell s, ← v.sheetAt_liftFace face hr zcell s x]
    exact hz.2
  exact ⟨active hx.1, active hx.2⟩

/-- A point on the half-level can be joined to the midpoint of any active
crossing edge by a segment in its lifted face. -/
theorem exists_path_to_cutMidpoint {p : CosetCover v a} {e : CutEdge v a S}
    (level : p ∈ halfLevel v a S) (active : activeEdge v a S p e) :
    ∃ γ : Path p (cutMidpoint v a e), ∀ t, γ t ∈ halfLevel v a S ∧ activeEdge v a S (γ t) e := by
  let cell := positiveSupport v a p
  let face := positiveSupport_face v a p
  let x : simplex cell := ⟨p.1.val, point_mem_supportSimplex v a p⟩
  have hi : e.val.1.1 ∈ cell := (mem_positiveSupport v a).mpr active.1.1
  have hj : e.val.2.1 ∈ cell := (mem_positiveSupport v a).mpr active.2.1
  let y := faceMidpoint (K := K) hi hj
  let L := v.liftFace face hi e.val.1.2
  have beg : L x = p := by
    change v.liftFace face hi e.val.1.2 x = p
    rw [← active.1.2]
    exact v.liftFace_at_point face x.property active.1.1
  have finish : L y = cutMidpoint v a e := liftFace_midpoint v a face e hi hj hi (Or.inl rfl)
  refine ⟨((simplexPath x y).map L.continuous).cast beg.symm finish.symm, ?_⟩
  intro t
  change L (simplexPath x y t) ∈ halfLevel v a S ∧ activeEdge v a S (L (simplexPath x y t)) e
  have lx : L x ∈ halfLevel v a S := beg.symm ▸ level
  have ly : L y ∈ halfLevel v a S := finish.symm ▸ cutMidpoint_half v a e
  have ex : activeEdge v a S (L x) e := beg.symm ▸ active
  refine ⟨lifted_path_half v a face hi e.val.1.2 x y lx ly t, ?_⟩
  by_cases before : t = 1
  · rw [before,Path.target,finish]
    exact cutMidpoint_active v a e
  · exact lifted_path_active_before_end v a face hi e.val.1.2 x y ex before

omit [Fintype V] in
theorem projected_triangle {x y z : V × Geometry.Schreier.Vertex a}
    (face : ({x,y,z} : Set (V × Geometry.Schreier.Vertex a)) ∈ liftedTriangles v a) :
    ({x.1,y.1,z.1} : Finset V) ∈ K.faces := by
  obtain ⟨i,j,k,cell,_,_,_,eq⟩ := face
  have side {u : V × Geometry.Schreier.Vertex a} (hu : u ∈ ({x,y,z} : Set (V × Geometry.Schreier.Vertex a))) :
      u.1 ∈ ({i.1,j.1,k.1} : Finset V) := by
    rw [eq] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> simp
  apply (K.isRelLowerSet_faces cell).2 _ (by simp)
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> exact side (by simp)

private theorem exists_path_of_common_face {cell : Finset V} (face : cell ∈ K.faces)
    (e f : CutEdge v a S)
    (ei : e.val.1.1 ∈ cell) (ej : e.val.2.1 ∈ cell) (fi : f.val.1.1 ∈ cell) (fj : f.val.2.1 ∈ cell)
    {root : V × Geometry.Schreier.Vertex a} (hr : root.1 ∈ cell)
    (re : root = e.val.1 ∨ root = e.val.2) (rf : root = f.val.1 ∨ root = f.val.2) :
    ∃ γ : Path (cutMidpoint v a e) (cutMidpoint v a f), ∀ t,
      γ t ∈ halfLevel v a S ∧ (activeEdge v a S (γ t) e ∨ activeEdge v a S (γ t) f) := by
  let x := faceMidpoint (K := K) ei ej
  let y := faceMidpoint (K := K) fi fj
  let L := v.liftFace face hr root.2
  have beg : L x = cutMidpoint v a e := liftFace_midpoint v a face e ei ej hr re
  have finish : L y = cutMidpoint v a f := liftFace_midpoint v a face f fi fj hr rf
  have lx : L x ∈ halfLevel v a S := beg.symm ▸ cutMidpoint_half v a e
  have ly : L y ∈ halfLevel v a S := finish.symm ▸ cutMidpoint_half v a f
  have ex : activeEdge v a S (L x) e := beg.symm ▸ cutMidpoint_active v a e
  refine ⟨((simplexPath x y).map L.continuous).cast beg.symm finish.symm, ?_⟩
  intro t
  change L (simplexPath x y t) ∈ halfLevel v a S ∧ _
  refine ⟨lifted_path_half v a face hr root.2 x y lx ly t, ?_⟩
  change activeEdge v a S (L (simplexPath x y t)) e ∨ activeEdge v a S (L (simplexPath x y t)) f
  by_cases before : t = 1
  · rw [before,Path.target,finish]
    exact Or.inr (cutMidpoint_active v a f)
  · exact Or.inl (lifted_path_active_before_end v a face hr root.2 x y ex before)

/-- Midpoint-graph edges are realized by actual segments in their lifted triangles. -/
theorem exists_path_between_adjacent_midpoints {e f : CutEdge v a S}
    (edge : (midpointGraph v a S).Adj e f) :
    ∃ γ : Path (cutMidpoint v a e) (cutMidpoint v a f), ∀ t,
      γ t ∈ halfLevel v a S ∧ (activeEdge v a S (γ t) e ∨ activeEdge v a S (γ t) f) := by
  rcases edge with ⟨same,_,face⟩ | ⟨same,_,face⟩
  · exact exists_path_of_common_face v a (projected_triangle v a face) e f
      (by simp) (by simp) (by simp [← same]) (by simp) (by simp) (Or.inl rfl) (Or.inl same)
  · exact exists_path_of_common_face v a (projected_triangle v a face) e f
      (by simp) (by simp) (by simp) (by simp [← same]) (by simp) (Or.inr rfl) (Or.inr same)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
