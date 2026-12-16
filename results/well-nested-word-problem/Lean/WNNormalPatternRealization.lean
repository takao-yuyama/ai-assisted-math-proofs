import WNNormalPatternCover

/-! Place the vertices of a normal type on their open lifted edges and
join paired germs by affine arcs in their lifted triangles. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

private def orderedEnds (e : Cell K 2) : {p : V × V // p.1 ≠ p.2 ∧ e.val = {p.1,p.2}} :=
  Classical.choice (by
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp e.property.2
    exact ⟨⟨(i,j),ne,eq⟩⟩)

omit [Fintype V] in
private theorem first_mem (e : Cell K 2) : (orderedEnds e).val.1 ∈ e.val := by
  let p := (orderedEnds e).val
  exact (congrArg (fun f : Finset V => p.1 ∈ f) (orderedEnds e).property.2).mpr
    (by change p.1 ∈ ({p.1,p.2} : Finset V); simp)

omit [Fintype V] in
private theorem last_mem (e : Cell K 2) : (orderedEnds e).val.2 ∈ e.val := by
  let p := (orderedEnds e).val
  exact (congrArg (fun f : Finset V => p.2 ∈ f) (orderedEnds e).property.2).mpr
    (by change p.2 ∈ ({p.1,p.2} : Finset V); simp)

/-- The first and last vertices of the chosen parametrization of an edge. -/
def edgeFirst (e : Cell K 2) : e.val := ⟨(orderedEnds e).val.1, first_mem e⟩

def edgeLast (e : Cell K 2) : e.val := ⟨(orderedEnds e).val.2, last_mem e⟩

omit [Fintype V] in
theorem edgeFirst_ne_edgeLast (e : Cell K 2) : (edgeFirst e).val ≠ (edgeLast e).val :=
  (orderedEnds e).property.1

omit [Fintype V] in
theorem edge_eq_endpoints (e : Cell K 2) : e.val = {(edgeFirst e).val,(edgeLast e).val} :=
  (orderedEnds e).property.2

/-- Choose one of the two parametrizations of each base edge. All lifts
use the same parametrization. -/
def edgeParameter (e : Cell K 2) : C(unitInterval, simplex e.val) :=
  let path := simplexPath (faceVertex (K := K) (first_mem e)) (faceVertex (K := K) (last_mem e))
  ⟨path, path.continuous⟩

@[simp] theorem edgeParameter_zero (e : Cell K 2) :
    edgeParameter e 0 = faceVertex (K := K) (edgeFirst e).property :=
  Path.source _

@[simp] theorem edgeParameter_one (e : Cell K 2) :
    edgeParameter e 1 = faceVertex (K := K) (edgeLast e).property :=
  Path.target _

omit [DecidableEq V] in
private theorem simplexPath_coord {c : Finset V} (x y : simplex c) (t : unitInterval) (i : V) :
    (simplexPath x y t).val i = (1-(t : ℝ)) * x.val i + (t : ℝ) * y.val i := by
  rw [simplexPath_val, AffineMap.lineMap_apply_module]
  rfl

theorem edgeParameter_pos_iff (e : Cell K 2) (t : unitInterval)
    (openEdge : (t : ℝ) ∈ Ioo (0 : ℝ) 1) (i : V) :
    0 < (edgeParameter e t).val i ↔ i ∈ e.val := by
  constructor
  · intro positive
    by_contra outside
    exact (ne_of_gt positive) ((edgeParameter e t).property.2.2 i outside)
  · intro member
    let p := orderedEnds e
    have pair : i ∈ ({p.val.1,p.val.2} : Finset V) := p.property.2 ▸ member
    have eval : (edgeParameter e t).val i =
        (1-(t : ℝ)) * (vertex K p.val.1).val i + (t : ℝ) * (vertex K p.val.2).val i :=
      simplexPath_coord _ _ t i
    rw [eval]
    rcases Finset.mem_insert.mp pair with rfl | second
    · have zero : (vertex K p.val.2).val p.val.1 = 0 := by simp [vertex, p.property.1]
      rw [vertex_coordinate_self, zero, mul_one, mul_zero, add_zero]
      exact sub_pos.mpr openEdge.2
    · obtain rfl := Finset.mem_singleton.mp second
      have zero : (vertex K p.val.1).val p.val.2 = 0 := by simp [vertex, p.property.1.symm]
      rw [vertex_coordinate_self, zero, mul_zero, mul_one, zero_add]
      exact openEdge.1

theorem edgeParameter_half (e : Cell K 2) {x y : V} (ends : e.val = {x,y})
    {t : unitInterval} (half : (t : ℝ) = 1/2) (i : V) :
    (edgeParameter e t).val i = ((vertex K x).val i + (vertex K y).val i) / 2 := by
  let p := orderedEnds e
  have hx : p.val.1 = x ∨ p.val.1 = y := by simpa [ends] using first_mem e
  have hy : p.val.2 = x ∨ p.val.2 = y := by simpa [ends] using last_mem e
  have eval : (edgeParameter e t).val i = (1-(t : ℝ)) * (vertex K p.val.1).val i +
      (t : ℝ) * (vertex K p.val.2).val i := simplexPath_coord _ _ t i
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (p.property.1 (hx.trans hy.symm)).elim
  · rw [eval, hx, hy, half]
    ring
  · rw [eval, hx, hy, half]
    ring
  · exact (p.property.1 (hx.trans hy.symm)).elim

private def includeSimplex {e f : Finset V} (inc : e ⊆ f) : C(simplex e, simplex f) where
  toFun x := ⟨x.val, x.property.1, x.property.2.1, fun i out => x.property.2.2 i (fun h => out (inc h))⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

omit [Fintype V] in
theorem edges_cover_triangle {e d : Cell K 2} {f : Cell K 3}
    (ef : e.val ⊆ f.val) (df : d.val ⊆ f.val) (different : e ≠ d) :
    e.val ∪ d.val = f.val := by
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset ef df)
  by_contra! smaller
  have atMostTwo : (e.val ∪ d.val).card ≤ 2 := by
    have three := f.property.2
    omega
  have first : e.val = e.val ∪ d.val :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [e.property.2]; exact atMostTwo)
  have second : d.val = e.val ∪ d.val :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [d.property.2]; exact atMostTwo)
  exact different (Subtype.ext (first.trans second.symm))

variable {G A P : Type*} [Group G] [MulAction Gᵐᵒᵖ A] [TopologicalSpace A] [DiscreteTopology A]
variable {v : Voltage K G}

abbrev LiftIncidence (v : Voltage K G) (A : Type*) [MulAction Gᵐᵒᵖ A] :=
  fun (e : LiftedCell v A 2) (f : LiftedCell v A 3) => e.Incidence f

private def closedParam (t : Ioo (0 : ℝ) 1) : unitInterval :=
  ⟨t.val,t.property.1.le,t.property.2.le⟩

namespace NormalType

variable (s : NormalType (LiftIncidence v A) P) (p : P → Ioo (0 : ℝ) 1)

/-- The geometric position of a vertex of the pattern in its lifted edge. -/
def realizeVertex (i : P) : v.TotalSpace (A := A) :=
  (s.edge i).realization (by decide) (edgeParameter (s.edge i).base (closedParam (p i)))

omit [Fintype V] [TopologicalSpace A] [DiscreteTopology A] in
theorem other_incidence (g : Germ (LiftIncidence v A) s.edge) :
    (s.edge (s.other g).vertex).Incidence g.face := by
  rw [← s.other_face g]
  exact (s.other g).property

private def vertexInFace {e : LiftedCell v A 2} {f : LiftedCell v A 3}
    (inc : e.Incidence f) (q : Ioo (0 : ℝ) 1) : simplex f.base.val :=
  includeSimplex inc.base_subset (edgeParameter e.base (closedParam q))

private theorem realizeVertex_eq_in_face {i : P} {f : LiftedCell v A 3}
    (inc : (s.edge i).Incidence f) :
    s.realizeVertex p i = f.realization (by decide) (vertexInFace inc (p i)) :=
  LiftedCell.realization_incidence (by decide) (by decide) inc _ _ rfl

private def arcInFace (g : Germ (LiftIncidence v A) s.edge) :
    Path (vertexInFace g.property (p g.vertex))
      (vertexInFace (s.other_incidence g) (p (s.other g).vertex)) :=
  simplexPath _ _

/-- The affine arc belonging to a germ, traversed towards its partner. -/
def realizeArc (g : Germ (LiftIncidence v A) s.edge) :
    Path (s.realizeVertex p g.vertex) (s.realizeVertex p (s.other g).vertex) :=
  ((s.arcInFace p g).map (g.face.realization (by decide)).continuous).cast
    (s.realizeVertex_eq_in_face p g.property) (s.realizeVertex_eq_in_face p (s.other_incidence g))

/-- In a chart of its lifted triangle, an arc is a straight simplex path. -/
theorem exists_realizeArc_eq_realization_simplexPath (g : Germ (LiftIncidence v A) s.edge) :
    ∃ x y : simplex g.face.base.val, ∀ t : unitInterval,
      g.face.realization (by decide) (simplexPath x y t) = s.realizeArc p g t :=
  ⟨vertexInFace g.property (p g.vertex),vertexInFace (s.other_incidence g) (p (s.other g).vertex),fun _ => rfl⟩

theorem realizeArc_coord (g : Germ (LiftIncidence v A) s.edge) (t : unitInterval) (i : V) :
    (s.realizeArc p g t).1.val i =
      (1-(t : ℝ)) * (s.realizeVertex p g.vertex).1.val i +
        (t : ℝ) * (s.realizeVertex p (s.other g).vertex).1.val i :=
  simplexPath_coord (vertexInFace g.property (p g.vertex))
    (vertexInFace (s.other_incidence g) (p (s.other g).vertex)) t i

/-- In one lifted face the realized arc is determined by the ordered
pair of its realized endpoints. -/
theorem realizeArc_eq_of_face_and_endpoints {Q : Type*} {r : NormalType (LiftIncidence v A) Q}
    (q : Q → Ioo (0 : ℝ) 1)
    (g : Germ (LiftIncidence v A) s.edge) (h : Germ (LiftIncidence v A) r.edge)
    (face : g.face = h.face)
    (first : s.realizeVertex p g.vertex = r.realizeVertex q h.vertex)
    (second : s.realizeVertex p (s.other g).vertex = r.realizeVertex q (r.other h).vertex)
    (t : unitInterval) : s.realizeArc p g t = r.realizeArc q h t := by
  have coordinates : (s.arcInFace p g t).val = (r.arcInFace q h t).val := by
    funext i
    change (s.realizeArc p g t).1.val i = (r.realizeArc q h t).1.val i
    rw [s.realizeArc_coord,r.realizeArc_coord,first,second]
  have realize (f f' : LiftedCell v A 3) (x : simplex f.base.val) (y : simplex f'.base.val)
      (eq : f = f') (xy : x.val = y.val) : f.realization (by decide) x = f'.realization (by decide) y := by
    subst f'
    rw [Subtype.ext xy]
  exact realize g.face h.face (s.arcInFace p g t) (r.arcInFace q h t) face coordinates

/-- The union of the placed vertices and the open affine arcs of a
normal pattern. The endpoints of each arc are already placed vertices. -/
def trace : Set (v.TotalSpace (A := A)) :=
  Set.range (s.realizeVertex p) ∪
    {z | ∃ (g : Germ (LiftIncidence v A) s.edge) (t : unitInterval),
      t.val ∈ Ioo 0 1 ∧ s.realizeArc p g t = z}

theorem trace_reindex {Q : Type*} (e : Q ≃ P) :
    (s.reindex e).trace (p ∘ e) = s.trace p := by
  have vertex (i : Q) : (s.reindex e).realizeVertex (p ∘ e) i = s.realizeVertex p (e i) := rfl
  have arc (g : Germ (LiftIncidence v A) (s.reindex e).edge) (t : unitInterval) :
      (s.reindex e).realizeArc (p ∘ e) g t = s.realizeArc p (s.reindexGermEquiv e g) t := by
    refine (s.reindex e).realizeArc_eq_of_face_and_endpoints (p ∘ e) p g (s.reindexGermEquiv e g)
      rfl (vertex _) ?_ t
    rw [← s.reindexGermEquiv_other]
    exact vertex _
  ext z
  constructor
  · rintro (⟨i,eq⟩ | ⟨g,t,inside,eq⟩)
    · exact Or.inl ⟨e i,(vertex i).symm.trans eq⟩
    · exact Or.inr ⟨s.reindexGermEquiv e g,t,inside,(arc g t).symm.trans eq⟩
  · rintro (⟨i,eq⟩ | ⟨g,t,inside,eq⟩)
    · obtain ⟨j,rfl⟩ := e.surjective i
      exact Or.inl ⟨j,(vertex j).trans eq⟩
    · obtain ⟨h,rfl⟩ := (s.reindexGermEquiv e).surjective g
      exact Or.inr ⟨h,t,inside,(arc h t).trans eq⟩

theorem realizeArc_sheetAt (g : Germ (LiftIncidence v A) s.edge) (t : unitInterval)
    (i : g.face.base.val) :
    v.sheetAt (s.realizeArc p g t) i.val = g.face.sheet i :=
  g.face.sheetAt_realization (by decide) (s.arcInFace p g t) i

theorem realizeVertex_support (i : P) (j : V) :
    0 < (s.realizeVertex p i).1.val j ↔ j ∈ (s.edge i).base.val :=
  edgeParameter_pos_iff _ _ (p i).property j

/-- A coordinate on the first side away from the second side recovers
the parameter of the affine arc. -/
theorem realizeArc_injective (g : Germ (LiftIncidence v A) s.edge) :
    Function.Injective (s.realizeArc p g) := by
  let e := s.edge g.vertex
  let d := s.edge (s.other g).vertex
  have nonincluded : ¬ e.base.val ⊆ d.base.val := by
    intro incl
    have base : e.base = d.base := Subtype.ext (Finset.eq_of_subset_of_card_le incl (by
      rw [e.base.property.2,d.base.property.2]))
    exact s.other_edge g (LiftedCell.eq_of_same_base_incident (by decide) (s.other_incidence g) g.property base.symm)
  change ¬ ∀ i ∈ e.base.val, i ∈ d.base.val at nonincluded
  push Not at nonincluded
  obtain ⟨i,hi,hnot⟩ := nonincluded
  have positive : 0 < (s.realizeVertex p g.vertex).1.val i := (s.realizeVertex_support p g.vertex i).mpr hi
  have vanish : (s.realizeVertex p (s.other g).vertex).1.val i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hnot ((s.realizeVertex_support p (s.other g).vertex i).mp h)))
      ((s.realizeVertex p (s.other g).vertex).1.property.1 i)
  intro t u eq
  have coord := congrArg (fun z : v.TotalSpace (A := A) => z.1.val i) eq
  change (s.realizeArc p g t).1.val i = (s.realizeArc p g u).1.val i at coord
  rw [s.realizeArc_coord p g t i,s.realizeArc_coord p g u i,vanish] at coord
  simp only [mul_zero,add_zero] at coord
  have param := mul_right_cancel₀ positive.ne' coord
  exact Subtype.ext (by linarith only [param])

/-- The interior of a normal arc lies in the open lifted triangle, and
each endpoint lies on its prescribed edge. -/
theorem realizeArc_support (g : Germ (LiftIncidence v A) s.edge) (t : unitInterval)
    (inside : (t : ℝ) ∈ Ioo (0 : ℝ) 1) (i : V) :
    0 < (s.realizeArc p g t).1.val i ↔ i ∈ g.face.base.val := by
  let e := s.edge g.vertex
  let d := s.edge (s.other g).vertex
  have ef : e.Incidence g.face := g.property
  have df : d.Incidence g.face := s.other_incidence g
  let x := vertexInFace ef (p g.vertex)
  let y := vertexInFace df (p (s.other g).vertex)
  change 0 < (simplexPath x y t).val i ↔ i ∈ g.face.base.val
  constructor
  · intro positive
    by_contra outside
    exact (ne_of_gt positive) ((simplexPath x y t).property.2.2 i outside)
  · intro member
    have different : e.base ≠ d.base := fun same => s.other_edge g
      (LiftedCell.eq_of_same_base_incident (by decide) df ef same.symm)
    rw [← edges_cover_triangle ef.base_subset df.base_subset different] at member
    rw [simplexPath_coord]
    rcases Finset.mem_union.mp member with left | right
    · have pos : 0 < x.val i := (edgeParameter_pos_iff e.base _ (p g.vertex).property i).mpr left
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr inside.2) pos)
        (mul_nonneg inside.1.le (y.property.1 i))
    · have pos : 0 < y.val i := (edgeParameter_pos_iff d.base _ (p (s.other g).vertex).property i).mpr right
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr inside.2.le) (x.property.1 i))
        (mul_pos inside.1 pos)

/-- Every affine extension of values on lifted vertices is affine along a realized arc. -/
theorem affineExtension_realizeArc (value : V × A → ℝ)
    (g : Germ (LiftIncidence v A) s.edge) (t : unitInterval) :
    v.affineExtension value (s.realizeArc p g t) =
      (1-(t : ℝ)) * v.affineExtension value (s.realizeVertex p g.vertex) +
        (t : ℝ) * v.affineExtension value (s.realizeVertex p (s.other g).vertex) := by
  let x := vertexInFace g.property (p g.vertex)
  let y := vertexInFace (s.other_incidence g) (p (s.other g).vertex)
  calc
    v.affineExtension value (s.realizeArc p g t) =
        (1-(t : ℝ)) * v.affineExtension value (g.face.realization (by decide) x) +
        (t : ℝ) * v.affineExtension value (g.face.realization (by decide) y) :=
      g.face.affineExtension_realization_path (by decide) value x y t
    _ = _ := by
      have first : g.face.realization (by decide) x = s.realizeVertex p g.vertex :=
        (s.realizeVertex_eq_in_face p g.property).symm
      have last : g.face.realization (by decide) y = s.realizeVertex p (s.other g).vertex :=
        (s.realizeVertex_eq_in_face p (s.other_incidence g)).symm
      rw [first, last]

end NormalType

end

end WellNestedWordProblem.Geometry.NormalPattern
