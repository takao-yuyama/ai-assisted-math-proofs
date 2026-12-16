import WellNestedWordProblem.AnnulusSplitting.CoverGraph
import WellNestedWordProblem.AnnulusSplitting.NormalTriangles
import WNPolyhedronCoverCoordinates

/-! The level set at height one half of the interpolated vertex indicator in
the cyclic cover, and its crossing midpoints. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackLevel : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

/-- The lift of a base vertex in the sheet seen by this point. -/
def vertexAt (p : CosetCover v a) (i : V) : V × Geometry.Schreier.Vertex a :=
  (i, v.sheetAt p i)

/-- A lifted vertex has positive barycentric coordinate at a point in the cover. -/
def activeVertex (p : CosetCover v a) (x : V × Geometry.Schreier.Vertex a) : Prop :=
  p.1 ∈ openStar K x.1 ∧ v.sheetAt p x.1 = x.2

theorem isOpen_activeVertex (x : V × Geometry.Schreier.Vertex a) :
    IsOpen {p | activeVertex v a p x} :=
  v.isOpen_star_sheet x.1 x.2

theorem activeVertex_at {p : CosetCover v a} {i : V} (hi : 0 < p.1.val i) :
    activeVertex v a p (vertexAt v a p i) := ⟨hi,rfl⟩

theorem activeVertex_eq_at {p : CosetCover v a} {x : V × Geometry.Schreier.Vertex a}
    (h : activeVertex v a p x) : x = vertexAt v a p x.1 :=
  Prod.ext rfl h.2.symm

theorem activeVertex_injective {p : CosetCover v a} {x y : V × Geometry.Schreier.Vertex a}
    (hx : activeVertex v a p x) (hy : activeVertex v a p y) (eq : x.1 = y.1) : x = y := by
  rw [activeVertex_eq_at v a hx, activeVertex_eq_at v a hy, eq]

theorem activeVertex_adj {p : CosetCover v a} {x y : V × Geometry.Schreier.Vertex a}
    (hx : activeVertex v a p x) (hy : activeVertex v a p y) (xy : x.1 ≠ y.1) :
    (liftedGraph v a).Adj x y := by
  have face : {x.1,y.1} ∈ K.faces := by
    apply face_of_positive K p.1 (by simp)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h
    · rw [h]; exact hx.1
    · rw [h]; exact hy.1
  refine ⟨⟨xy,face⟩, ?_⟩
  have sheet := v.sheetAt_chart hx.1 hy.1
  rw [hx.2, hy.2] at sheet
  exact sheet.symm

theorem activeVertex_triangle {p : CosetCover v a} {x y z : V × Geometry.Schreier.Vertex a}
    (hx : activeVertex v a p x) (hy : activeVertex v a p y) (hz : activeVertex v a p z)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1) :
    ({x,y,z} : Set (V × Geometry.Schreier.Vertex a)) ∈ liftedTriangles v a :=
  ⟨x,y,z,triangle_of_positive K p.1 hx.1 hy.1 hz.1,
    activeVertex_adj v a hx hy xy, activeVertex_adj v a hy hz yz,
    activeVertex_adj v a hz hx zx,rfl⟩

/-- The smallest base face containing the projection of a covered point. -/
def positiveSupport (p : CosetCover v a) : Finset V :=
  open Classical in Finset.univ.filter (fun i => 0 < p.1.val i)

@[simp] theorem mem_positiveSupport {p : CosetCover v a} {i : V} :
    i ∈ positiveSupport v a p ↔ 0 < p.1.val i := by
  classical
  simp [positiveSupport]

theorem positiveSupport_face (p : CosetCover v a) : positiveSupport v a p ∈ K.faces := by
  obtain ⟨i,hi⟩ := exists_positive K p.1
  exact face_of_positive K p.1 ⟨i,(mem_positiveSupport v a).mpr hi⟩
    (fun _ hj => (mem_positiveSupport v a).mp hj)

theorem point_mem_supportSimplex (p : CosetCover v a) : p.1.val ∈ simplex (positiveSupport v a p) :=
  ⟨p.1.property.1,p.1.property.2.1,fun i hi =>
    le_antisymm (le_of_not_gt (fun h => hi ((mem_positiveSupport v a).mpr h))) (p.1.property.1 i)⟩

variable (S : Set (V × Geometry.Schreier.Vertex a))

/-- The cut indicator extended affinely over each lifted simplex. -/
def height (p : CosetCover v a) : ℝ :=
  v.affineExtension (fun x => (cutValue S x : ℝ)) p

theorem continuous_height : Continuous (height v a S) :=
  v.continuous_affineExtension (A := Geometry.Schreier.Vertex a) (fun x => (cutValue S x : ℝ))

theorem height_compl (p : CosetCover v a) : height v a Sᶜ p = 1 - height v a S p := by
  classical
  simp only [height,Voltage.affineExtension]
  calc
    _ = ∑ i : V, (p.1.val i - p.1.val i * (cutValue S (i,v.sheetAt p i) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (i,v.sheetAt p i) ∈ S <;> simp [cutValue,h]
    _ = _ := by rw [Finset.sum_sub_distrib,p.1.property.2.1]

def halfLevel : Set (CosetCover v a) := {p | height v a S p = 1 / 2}

theorem isClosed_halfLevel : IsClosed (halfLevel v a S) :=
  isClosed_eq (continuous_height v a S) continuous_const

theorem height_at_vertex (x : V × Geometry.Schreier.Vertex a) :
    height v a S (fiberAtVertex v a x.1 x.2).val = cutValue S x :=
  v.affineExtension_vertex _ x.1 x.2

abbrev CutEdge := crossingEdges (liftedGraph v a) S

abbrev midpointGraph := normalMidpointGraphOn (liftedGraph v a) S (liftedTriangles v a)

def activeEdge (p : CosetCover v a) (e : CutEdge v a S) : Prop :=
  activeVertex v a p e.val.1 ∧ activeVertex v a p e.val.2

theorem isOpen_activeEdge (e : CutEdge v a S) : IsOpen {p | activeEdge v a S p e} :=
  (isOpen_activeVertex v a e.val.1).inter (isOpen_activeVertex v a e.val.2)

/-- At the half-level there is at least one crossed edge in the support. -/
theorem exists_activeEdge {p : CosetCover v a} (half : p ∈ halfLevel v a S) :
    ∃ e : CutEdge v a S, activeEdge v a S p e := by
  classical
  have zero {i : V} (h : ¬ 0 < p.1.val i) := le_antisymm (le_of_not_gt h) (p.1.property.1 i)
  have inside : ∃ i, 0 < p.1.val i ∧ vertexAt v a p i ∈ S := by
    by_contra! absent
    have eq : height v a S p = 0 := by
      unfold height Voltage.affineExtension
      apply Finset.sum_eq_zero
      intro i _
      by_cases pos : 0 < p.1.val i
      · change p.1.val i * (cutValue S (vertexAt v a p i) : ℝ) = 0
        simp [cutValue, absent i pos]
      · rw [zero pos, zero_mul]
    change height v a S p = 1/2 at half
    norm_num [eq] at half
  have outside : ∃ i, 0 < p.1.val i ∧ vertexAt v a p i ∉ S := by
    by_contra! absent
    have eq : height v a S p = 1 := by
      unfold height Voltage.affineExtension
      rw [← p.1.property.2.1]
      apply Finset.sum_congr rfl
      intro i _
      by_cases pos : 0 < p.1.val i
      · change p.1.val i * (cutValue S (vertexAt v a p i) : ℝ) = p.1.val i
        simp [cutValue, absent i pos]
      · rw [zero pos, zero_mul]
    change height v a S p = 1/2 at half
    norm_num [eq] at half
  obtain ⟨i,hi,inside⟩ := inside
  obtain ⟨j,hj,outside⟩ := outside
  have ne : i ≠ j := by rintro rfl; exact outside inside
  let x := vertexAt v a p i
  let y := vertexAt v a p j
  have hx : activeVertex v a p x := activeVertex_at v a hi
  have hy : activeVertex v a p y := activeVertex_at v a hj
  exact ⟨⟨(x,y), activeVertex_adj v a hx hy ne, inside, outside⟩, hx, hy⟩

/-- In a two-dimensional complex, two different active crossing edges at
the same point are joined in the midpoint graph. -/
theorem activeEdges_eq_or_adj (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    {p : CosetCover v a} {e f : CutEdge v a S}
    (he : activeEdge v a S p e) (hf : activeEdge v a S p f) :
    e = f ∨ (midpointGraph v a S).Adj e f := by
  classical
  have ne {x y : V × Geometry.Schreier.Vertex a} (hx : activeVertex v a p x) (hy : activeVertex v a p y)
      (inside : x ∈ S) (outside : y ∉ S) : x.1 ≠ y.1 :=
    fun h => outside (activeVertex_injective v a hx hy h ▸ inside)
  have e_ne := ne he.1 he.2 e.property.2.1 e.property.2.2
  have f_ne := ne hf.1 hf.2 f.property.2.1 f.property.2.2
  have cross₁ := ne he.1 hf.2 e.property.2.1 f.property.2.2
  have cross₂ := ne hf.1 he.2 f.property.2.1 e.property.2.2
  by_cases ins : e.val.1.1 = f.val.1.1
  · have eq := activeVertex_injective v a he.1 hf.1 ins
    by_cases outs : e.val.2.1 = f.val.2.1
    · exact Or.inl (Subtype.ext (Prod.ext eq (activeVertex_injective v a he.2 hf.2 outs)))
    · exact Or.inr (Or.inl ⟨eq,activeVertex_adj v a he.2 hf.2 outs,
        activeVertex_triangle v a he.1 he.2 hf.2 e_ne outs cross₁.symm⟩)
  by_cases outs : e.val.2.1 = f.val.2.1
  · exact Or.inr (Or.inr ⟨activeVertex_injective v a he.2 hf.2 outs,activeVertex_adj v a he.1 hf.1 ins,
       activeVertex_triangle v a he.2 he.1 hf.1 e_ne.symm ins cross₂⟩)
  let cell := positiveSupport v a p
  let four : Finset V := {e.val.1.1,e.val.2.1,f.val.1.1,f.val.2.1}
  have subset : four ⊆ cell := by
    intro i hi
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hi
    apply (mem_positiveSupport v a).mpr
    rcases hi with h | h | h | h
    all_goals rw [h]; first | exact he.1.1 | exact he.2.1 | exact hf.1.1 | exact hf.2.1
  have four_card : four.card = 4 := by simp [four, e_ne, f_ne, cross₁, cross₂.symm, ins, outs]
  have le := (Finset.card_le_card subset).trans (dim cell (positiveSupport_face v a p))
  rw [four_card] at le
  omega

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
