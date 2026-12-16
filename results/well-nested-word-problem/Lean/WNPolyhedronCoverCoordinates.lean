import WNPolyhedronEdgeLifts

/-! Chart coordinates and affine interpolation of vertex values on discrete covers
of finite simplicial complexes. -/

namespace WNExternal.OpenAI.Polyhedron

open Set
open scoped Topology BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

/-- The straight path between two points of a simplex, in the simplex itself. -/
def simplexPath {cell : Finset V} (x y : simplex cell) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t, (simplex_convex cell).segment_subset
    x.property y.property (Path.range_segment x.val y.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

omit [DecidableEq V] in
theorem simplexPath_val {cell : Finset V} (x y : simplex cell) (t : unitInterval) :
    (simplexPath x y t).val = AffineMap.lineMap x.val y.val (t : ℝ) := rfl

namespace Voltage

variable {G A : Type*} [Group G] [MulAction Gᵐᵒᵖ A] [TopologicalSpace A] [DiscreteTopology A]
variable (v : Voltage K G)

/-- The sheet coordinate in the chart at a vertex. Over its open star this
is the sheet of the corresponding vertex in the lifted face. -/
def sheetAt (p : v.TotalSpace (A := A)) (i : V) : A :=
  ((v.core (A := A)).localTriv i p).2

theorem sheetAt_chart {p : v.TotalSpace (A := A)} {i j : V}
    (hi : p.1 ∈ openStar K i) (hj : p.1 ∈ openStar K j) :
    v.sheetAt p j = rightAct (v.value i j) (v.sheetAt p i) := by
  let k := (v.core (A := A)).indexAt p.1
  let s : A := p.2
  change rightAct (v.value k j) s = rightAct (v.value i j) (rightAct (v.value k i) s)
  rw [← rightAct_mul, v.triangle k i j
    (triangle_of_positive K p.1 ((v.core (A := A)).mem_baseSet_at p.1) hi hj)]

theorem isOpen_star_sheet (i : V) (s : A) :
    IsOpen {p : v.TotalSpace (A := A) | p.1 ∈ openStar K i ∧ v.sheetAt p i = s} := by
  let e := ((v.core (A := A)).localTriv i).toOpenPartialHomeomorph
  have eq : {p : v.TotalSpace (A := A) | p.1 ∈ openStar K i ∧ v.sheetAt p i = s} =
      e.source ∩ e ⁻¹' (univ ×ˢ {s}) := by
    ext p
    change (p.1 ∈ openStar K i ∧ v.sheetAt p i = s) ↔
      (p.1 ∈ openStar K i ∧ True ∧ (e p).2 = s)
    exact and_congr_right (fun _ => ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩)
  rw [eq]
  exact e.isOpen_inter_preimage (isOpen_univ.prod (isOpen_discrete ({s} : Set A)))

theorem eq_of_base_and_sheet {p q : v.TotalSpace (A := A)} {i : V}
    (hi : p.1 ∈ openStar K i) (base : p.1 = q.1) (sheet : v.sheetAt p i = v.sheetAt q i) :
    p = q := by
  let e := ((v.core (A := A)).localTriv i).toOpenPartialHomeomorph
  have hq : q.1 ∈ openStar K i := base ▸ hi
  exact e.injOn hi hq (Prod.ext base sheet)

omit [Fintype V] in
private theorem three_face_of_members {cell : Finset V} (face : cell ∈ K.faces) {i j k : V}
    (hi : i ∈ cell) (hj : j ∈ cell) (hk : k ∈ cell) : {i,j,k} ∈ K.faces := by
  apply (K.isRelLowerSet_faces face).2 _ (by simp)
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> assumption

theorem sheetAt_liftFace {cell : Finset V} (face : cell ∈ K.faces) {root j : V}
    (hr : root ∈ cell) (hj : j ∈ cell) (s : A) (x : simplex cell) :
    v.sheetAt (v.liftFace face hr s x) j = rightAct (v.value root j) s := by
  let y := faceInclusion face x
  let i := (v.core (A := A)).indexAt y
  have hi : i ∈ cell := mem_face_of_openStar ((v.core (A := A)).mem_baseSet_at y) x.property
  change rightAct (v.value i j) (rightAct (v.value root i) s) = rightAct (v.value root j) s
  rw [← rightAct_mul, v.triangle root i j (three_face_of_members face hr hi hj)]

theorem liftFace_at_point {cell : Finset V} (face : cell ∈ K.faces) {p : v.TotalSpace (A := A)}
    (hp : p.1.val ∈ simplex cell) {i : V} (hi : p.1 ∈ openStar K i) :
    v.liftFace face (mem_face_of_openStar hi hp) (v.sheetAt p i) ⟨p.1.val, hp⟩ = p := by
  let e := ((v.core (A := A)).localTriv i).toOpenPartialHomeomorph
  exact e.left_inv hi

/-- Interpolate any real-valued function on the lifted vertices. Values are
weighted by the barycentric coordinates of the projected point. -/
def affineExtension (f : V × A → ℝ) (p : v.TotalSpace (A := A)) : ℝ :=
  ∑ j : V, p.1.val j * f (j, v.sheetAt p j)

theorem continuous_affineExtension (f : V × A → ℝ) : Continuous (v.affineExtension f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let i := (v.core (A := A)).indexAt p.1
  let e := ((v.core (A := A)).localTriv i).toOpenPartialHomeomorph
  let chartValue (q : v.TotalSpace (A := A)) :=
    ∑ j : V, q.1.val j * f (j, rightAct (v.value i j) (e q).2)
  have continuousChart : ContinuousOn chartValue e.source := by
    apply continuousOn_finsetSum
    intro j _
    have coeff : Continuous (fun q : v.TotalSpace (A := A) => q.1.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp (v.core (A := A)).continuous_proj)
    have values : Continuous (fun s : A => f (j, rightAct (v.value i j) s)) :=
      continuous_of_discreteTopology
    exact coeff.continuousOn.mul (values.comp_continuousOn
      (continuous_snd.comp_continuousOn e.continuousOn))
  have hp : p ∈ e.source := (v.core (A := A)).mem_baseSet_at p.1
  refine (continuousChart.congr ?_).continuousAt (e.open_source.mem_nhds hp)
  intro q hq
  apply Finset.sum_congr rfl
  intro j _
  by_cases pos : 0 < q.1.val j
  · have sheet := v.sheetAt_chart (p := q) (i := i) (j := j) hq pos
    rw [sheet]
    rfl
  · rw [le_antisymm (le_of_not_gt pos) (q.1.property.1 j), zero_mul, zero_mul]

theorem affineExtension_liftFace {cell : Finset V} (face : cell ∈ K.faces) {root : V}
    (hr : root ∈ cell) (s : A) (f : V × A → ℝ) (x : simplex cell) :
    v.affineExtension f (v.liftFace face hr s x) =
      ∑ j ∈ cell, x.val j * f (j, rightAct (v.value root j) s) := by
  change (∑ j : V, x.val j * f (j, v.sheetAt (v.liftFace face hr s x) j)) = _
  rw [← Finset.sum_subset (Finset.subset_univ cell) (fun j _ hj => by
    rw [x.property.2.2 j hj, zero_mul])]
  exact Finset.sum_congr rfl fun j hj => by rw [v.sheetAt_liftFace face hr hj s x]

theorem affineExtension_liftFace_path {cell : Finset V} (face : cell ∈ K.faces) {root : V}
    (hr : root ∈ cell) (s : A) (f : V × A → ℝ) (x y : simplex cell) (t : unitInterval) :
    v.affineExtension f (v.liftFace face hr s (simplexPath x y t)) =
      (1 - (t : ℝ)) * v.affineExtension f (v.liftFace face hr s x) +
        (t : ℝ) * v.affineExtension f (v.liftFace face hr s y) := by
  simp only [affineExtension_liftFace, simplexPath_val, AffineMap.lineMap_apply_module, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem affineExtension_vertex (f : V × A → ℝ) (i : V) (s : A) :
    v.affineExtension f (v.vertexFiber i s).val = f (i,s) := by
  have h := v.affineExtension_liftFace (K.singleton_mem i) (Finset.mem_singleton_self i)
    s f (faceVertex (K := K) (Finset.mem_singleton_self i))
  rw [v.liftFace_vertex, v.self, rightAct_one] at h
  simpa [faceVertex, v.self, rightAct_one] using h

end Voltage

end

end WNExternal.OpenAI.Polyhedron
