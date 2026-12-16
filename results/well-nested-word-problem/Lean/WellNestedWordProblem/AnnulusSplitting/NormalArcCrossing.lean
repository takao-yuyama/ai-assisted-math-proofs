import WellNestedWordProblem.AnnulusSplitting.PatternCocycle
import WNNormalPatternLength
import WNOrientedLevelCrossings
import Mathlib.Topology.Maps.Proper.Basic

/-! A realized normal arc is a level line in its triangle. Its local
oriented intersection count can therefore be computed from the two sides
of that line at the endpoints of a transverse test path. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators
open WellNestedWordProblem.Geometry.LevelCrossing

variable {V G A P : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable {s : NormalType (LiftIncidence v A) P}

/-- The common corner and the other endpoint of each of the two sides
joined by an arc. The endpoints refer to the base triangle. -/
structure ArcCorners (g : Germ (LiftIncidence v A) s.edge) where
  corner : V
  first : V
  last : V
  corner_ne_first : corner ≠ first
  corner_ne_last : corner ≠ last
  first_ne_last : first ≠ last
  firstEdge : (s.edge g.vertex).base.val = {corner,first}
  lastEdge : (s.edge (s.other g).vertex).base.val = {corner,last}

omit [Fintype V] in
private theorem edge_eq_pair_at {S : Finset V} (card : S.card = 2) {i : V} (hi : i ∈ S) :
    ∃ j, i ≠ j ∧ S = {i,j} := by
  obtain ⟨j,k,ne,eq⟩ := Finset.card_eq_two.mp card
  rw [eq,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi | hi
  · subst i
    exact ⟨k,ne,eq⟩
  · subst i
    exact ⟨j,ne.symm,eq.trans (Finset.pair_comm j k)⟩

omit [Fintype V] in
theorem arcCorners_nonempty (g : Germ (LiftIncidence v A) s.edge) : Nonempty (ArcCorners g) := by
  let e := (s.edge g.vertex).base
  let d := (s.edge (s.other g).vertex).base
  have ne : e ≠ d := fun eq => s.other_edge g
    (LiftedCell.eq_of_same_base_incident (by decide) (s.other_incidence g) g.property eq.symm)
  have union := edges_cover_triangle g.property.base_subset (s.other_incidence g).base_subset ne
  have one : (e.val ∩ d.val).card = 1 := by
    have add := Finset.card_inter_add_card_union e.val d.val
    rw [union,e.property.2,d.property.2,g.face.base.property.2] at add
    omega
  obtain ⟨i,inter⟩ := Finset.card_eq_one.mp one
  have mem : i ∈ e.val ∩ d.val := by simp [inter]
  obtain ⟨j,ij,first⟩ := edge_eq_pair_at e.property.2 (Finset.mem_inter.mp mem).1
  obtain ⟨k,ik,last⟩ := edge_eq_pair_at d.property.2 (Finset.mem_inter.mp mem).2
  refine ⟨⟨i,j,k,ij,ik,fun eq => ne (Subtype.ext ?_),first,last⟩⟩
  rw [first,last,eq]

/-- The ordered corners of the sides joined by this germ. -/
noncomputable def arcCorners (g : Germ (LiftIncidence v A) s.edge) : ArcCorners g :=
  (arcCorners_nonempty g).some

namespace ArcCorners

variable {g : Germ (LiftIncidence v A) s.edge} (c : ArcCorners g)

omit [Fintype V] in
theorem faceBase : g.face.base.val = {c.corner,c.first,c.last} := by
  have ne : (s.edge g.vertex).base ≠ (s.edge (s.other g).vertex).base :=
    fun eq => s.other_edge g
      (LiftedCell.eq_of_same_base_incident (by decide) (s.other_incidence g) g.property eq.symm)
  rw [← edges_cover_triangle g.property.base_subset (s.other_incidence g).base_subset ne,
    c.firstEdge,c.lastEdge]
  ext i
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

/-- Reversing the germ order retains the common corner and swaps the
two outer corners. -/
def swap : ArcCorners (s.other g) where
  corner := c.corner
  first := c.last
  last := c.first
  corner_ne_first := c.corner_ne_last
  corner_ne_last := c.corner_ne_first
  first_ne_last := c.first_ne_last.symm
  firstEdge := c.lastEdge
  lastEdge := by rw [s.other_other g]; exact c.firstEdge

omit [Fintype V] in
theorem cornerData_unique (d : ArcCorners g) : c = d := by
  have first : d.corner = c.corner ∨ d.corner = c.first := by
    have mem : d.corner ∈ ({c.corner,c.first} : Finset V) := by
      rw [← c.firstEdge,d.firstEdge]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using mem
  have last : d.corner = c.corner ∨ d.corner = c.last := by
    have mem : d.corner ∈ ({c.corner,c.last} : Finset V) := by
      rw [← c.lastEdge,d.lastEdge]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using mem
  have corner : d.corner = c.corner := first.elim id (fun eq =>
    last.elim id (fun eq' => (c.first_ne_last (eq.symm.trans eq')).elim))
  have first' : d.first = c.first := by
    have mem : d.first ∈ ({c.corner,c.first} : Finset V) := by
      rw [← c.firstEdge,d.firstEdge]
      simp
    rw [Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.resolve_left (fun h => d.corner_ne_first (corner.trans h.symm))
  have last' : d.last = c.last := by
    have mem : d.last ∈ ({c.corner,c.last} : Finset V) := by
      rw [← c.lastEdge,d.lastEdge]
      simp
    rw [Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.resolve_left (fun h => d.corner_ne_last (corner.trans h.symm))
  cases c
  cases d
  cases corner
  cases first'
  cases last'
  rfl

variable [TopologicalSpace A] [DiscreteTopology A] (p : P → Ioo (0 : ℝ) 1)

noncomputable section

private def firstWeight : ℝ := (s.realizeVertex p g.vertex).1.val c.first

private def lastWeight : ℝ := (s.realizeVertex p (s.other g).vertex).1.val c.last

private theorem firstWeight_pos : 0 < c.firstWeight p :=
  (s.realizeVertex_support p g.vertex c.first).mpr (by rw [c.firstEdge]; simp)

private theorem lastWeight_pos : 0 < c.lastWeight p :=
  (s.realizeVertex_support p (s.other g).vertex c.last).mpr (by rw [c.lastEdge]; simp)

private theorem vertex_coord_zero (r : P) {i : V} (hi : i ∉ (s.edge r).base.val) :
    (s.realizeVertex p r).1.val i = 0 :=
  le_antisymm (le_of_not_gt (mt ((s.realizeVertex_support p r i).mp) hi))
    ((s.realizeVertex p r).1.property.1 i)

private theorem first_off : (s.realizeVertex p (s.other g).vertex).1.val c.first = 0 :=
  vertex_coord_zero p _ (by rw [c.lastEdge]; simp [c.corner_ne_first.symm,c.first_ne_last])

private theorem last_off : (s.realizeVertex p g.vertex).1.val c.last = 0 :=
  vertex_coord_zero p _ (by rw [c.firstEdge]; simp [c.corner_ne_last.symm,c.first_ne_last.symm])

/-- The normal arc is the level (1) of the linear form obtained by
normalizing the two outer barycentric coordinates at the endpoints. -/
def arcHeight : C(v.TotalSpace (A := A), ℝ) where
  toFun q := q.1.val c.first / c.firstWeight p + q.1.val c.last / c.lastWeight p
  continuous_toFun :=
    let coordinate (i : V) : Continuous (fun q : v.TotalSpace (A := A) => q.1.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (v.core (A := A)).continuous_proj)
    ((coordinate c.first).div_const (c.firstWeight p)).add
      ((coordinate c.last).div_const (c.lastWeight p))

theorem arcHeight_swap (q : v.TotalSpace (A := A)) :
    c.swap.arcHeight p q = c.arcHeight p q := by
  simp only [arcHeight,swap,firstWeight,lastWeight,ContinuousMap.coe_mk,s.other_other g,add_comm]

theorem arcHeight_realizeArc (t : unitInterval) : c.arcHeight p (s.realizeArc p g t) = 1 := by
  change (s.realizeArc p g t).1.val c.first / c.firstWeight p +
    (s.realizeArc p g t).1.val c.last / c.lastWeight p = 1
  rw [s.realizeArc_coord p g t c.first, s.realizeArc_coord p g t c.last,c.first_off p,c.last_off p]
  change ((1 - (t : ℝ)) * c.firstWeight p + (t : ℝ) * 0) / c.firstWeight p +
    ((1 - (t : ℝ)) * 0 + (t : ℝ) * c.lastWeight p) / c.lastWeight p = 1
  rw [mul_zero,add_zero,mul_zero,zero_add,mul_div_cancel_right₀ _ (c.firstWeight_pos p).ne',
    mul_div_cancel_right₀ _ (c.lastWeight_pos p).ne',sub_add_cancel]

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem triangle_coords_unique {x y : V → ℝ}
    (hx : x ∈ simplex ({c.corner,c.first,c.last} : Finset V))
    (hy : y ∈ simplex ({c.corner,c.first,c.last} : Finset V))
    (first : x c.first = y c.first) (last : x c.last = y c.last) : x = y := by
  have total {w : V → ℝ} (hw : w ∈ simplex ({c.corner,c.first,c.last} : Finset V)) :
      w c.corner + (w c.first + w c.last) = 1 := by
    have sum := hw.2.1
    rw [← Finset.sum_subset (Finset.subset_univ ({c.corner,c.first,c.last} : Finset V))
      (fun i _ hi => hw.2.2 i hi)] at sum
    have off : c.corner ∉ ({c.first,c.last} : Finset V) := by
      simp [c.corner_ne_first,c.corner_ne_last]
    rw [Finset.sum_insert off,Finset.sum_pair c.first_ne_last] at sum
    exact sum
  have corner : x c.corner = y c.corner := by
    have a := total hx
    have b := total hy
    linarith
  funext i
  by_cases hi : i ∈ ({c.corner,c.first,c.last} : Finset V)
  · rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact corner
    · exact first
    · exact last
  · rw [hx.2.2 i hi,hy.2.2 i hi]

/-- Within the given lifted triangle, the level consists exactly of the
realized arc, including its endpoints on the two sides. -/
theorem arcHeight_eq_one_iff (q : simplex g.face.base.val) :
    c.arcHeight p (g.face.realization (by decide) q) = 1 ↔
      g.face.realization (by decide) q ∈ range (s.realizeArc p g) := by
  constructor
  · intro on
    change q.val c.first / c.firstWeight p + q.val c.last / c.lastWeight p = 1 at on
    let t₀ := q.val c.last / c.lastWeight p
    have lower : 0 ≤ t₀ := div_nonneg (q.property.1 c.last) (c.lastWeight_pos p).le
    have upper : t₀ ≤ 1 := by
      have nonneg : 0 ≤ q.val c.first / c.firstWeight p :=
        div_nonneg (q.property.1 c.first) (c.firstWeight_pos p).le
      change q.val c.first / c.firstWeight p + t₀ = 1 at on
      linarith
    let t : unitInterval := ⟨t₀,lower,upper⟩
    let point := s.realizeArc p g t
    refine ⟨t,?_⟩
    have first : point.1.val c.first = q.val c.first := by
      rw [s.realizeArc_coord p g t c.first,c.first_off p,mul_zero,add_zero]
      change (1 - t₀) * c.firstWeight p = q.val c.first
      change q.val c.first / c.firstWeight p + t₀ = 1 at on
      rw [show 1 - t₀ = q.val c.first / c.firstWeight p by linarith,
        div_mul_cancel₀ _ (c.firstWeight_pos p).ne']
    have last : point.1.val c.last = q.val c.last := by
      rw [s.realizeArc_coord p g t c.last,c.last_off p,mul_zero,zero_add]
      exact div_mul_cancel₀ _ (c.lastWeight_pos p).ne'
    have tri : point.1.val ∈ simplex g.face.base.val := by
      refine ⟨point.1.property.1,point.1.property.2.1,fun i outside => ?_⟩
      rw [s.realizeArc_coord p g t i,vertex_coord_zero p _ (fun hi => outside (g.property.base_subset hi)),
        vertex_coord_zero p _ (fun hi => outside ((s.other_incidence g).base_subset hi))]
      simp
    have base : point.1.val = q.val :=
      c.triangle_coords_unique (c.faceBase ▸ tri) (c.faceBase ▸ q.property) first last
    obtain ⟨i,hi⟩ := exists_positive K point.1
    have member := mem_face_of_openStar hi tri
    exact v.eq_of_base_and_sheet hi (Subtype.ext base)
      ((s.realizeArc_sheetAt p g t ⟨i,member⟩).trans
        (g.face.sheetAt_realization (by decide) q ⟨i,member⟩).symm)
  · rintro ⟨t,eq⟩
    rw [← eq]
    exact c.arcHeight_realizeArc p t

private def heightAlong (γ : C(ℝ, simplex g.face.base.val)) : ℝ → ℝ :=
  fun t => c.arcHeight p (g.face.realization (by decide) (γ t))

/-- For a path in one lifted triangle with transverse hits and endpoints
off the arc, the cooriented signed sum of hits is the endpoint side
difference, weighted by the sign of the common corner. -/
theorem signed_arc_count_eq_endpoint_index {sign : P → V → ℤ}
    (γ : C(ℝ, simplex g.face.base.val)) {l r : ℝ} (lr : l ≤ r)
    (ends : g.face.realization (by decide) (γ l) ∉ range (s.realizeArc p g) ∧
      g.face.realization (by decide) (γ r) ∉ range (s.realizeArc p g))
    (transverse : ∀ t ∈ Ioo l r, g.face.realization (by decide) (γ t) ∈ range (s.realizeArc p g) →
      TransverseAt (c.heightAlong p γ) 1 t) :
    ∃ hits : Finset ℝ,
      (∀ t, t ∈ hits ↔ t ∈ Ioo l r ∧ g.face.realization (by decide) (γ t) ∈ range (s.realizeArc p g)) ∧
      (∑ t ∈ hits, sign g.vertex c.corner * LevelCrossing.sign (c.heightAlong p γ) 1 t) =
        sign g.vertex c.corner * index (c.heightAlong p γ) 1 l r := by
  have continuous : Continuous (c.heightAlong p γ) :=
    (c.arcHeight p).continuous.comp ((g.face.realization (by decide)).continuous.comp γ.continuous)
  have eq (t : ℝ) := c.arcHeight_eq_one_iff p (γ t)
  obtain ⟨hits,listed,count⟩ := exists_signed_count_eq_index lr continuous
    ⟨fun hit => ends.1 ((eq l).mp hit),fun hit => ends.2 ((eq r).mp hit)⟩
    (fun t ht hit => transverse t ht ((eq t).mp hit))
  exact ⟨hits,fun t => (listed t).trans (and_congr_right (fun _ => eq t)),by
    rw [← Finset.mul_sum,count]⟩

private theorem vertex_coord_lt_one (r : P) {i j : V} (ne : i ≠ j)
    (hj : j ∈ (s.edge r).base.val) : (s.realizeVertex p r).1.val i < 1 := by
  let w := (s.realizeVertex p r).1
  have positive : 0 < w.val j := (s.realizeVertex_support p r j).mpr hj
  have sm : (∑ k ∈ ({i,j} : Finset V), w.val k) ≤ ∑ k : V, w.val k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => w.property.1 k)
  rw [Finset.sum_pair ne,w.property.2.1] at sm
  exact lt_of_lt_of_le (lt_add_of_pos_right _ positive) sm

private theorem firstWeight_lt_one : c.firstWeight p < 1 :=
  vertex_coord_lt_one p _ c.corner_ne_first.symm (by rw [c.firstEdge]; simp)

private theorem lastWeight_lt_one : c.lastWeight p < 1 :=
  vertex_coord_lt_one p _ c.corner_ne_last.symm (by rw [c.lastEdge]; simp)

private theorem side_coords_add {x y : V} (ne : x ≠ y) {r : V → ℝ}
    (hr : r ∈ simplex ({x,y} : Finset V)) : r x + r y = 1 := by
  have total := hr.2.1
  rw [← Finset.sum_subset (Finset.subset_univ ({x,y} : Finset V))
    (fun i _ hi => hr.2.2 i hi),Finset.sum_pair ne] at total
  exact total

/-- On the first side, the oriented difference from either endpoint depends
only on the location and sign of the pattern point on that side. -/
theorem oriented_side_on_first_edge {sign : P → V → ℤ} (orient : s.Coorientation sign)
    (q : simplex g.face.base.val) (along : q.val ∈ simplex ({c.corner,c.first} : Finset V))
    (off : c.arcHeight p (g.face.realization (by decide) q) ≠ 1) :
    let h := side 1 (c.arcHeight p (g.face.realization (by decide) q))
    (sign g.vertex c.corner * h =
      sign g.vertex c.corner * (if c.firstWeight p < q.val c.first then 1 else 0)) ∧
    (sign g.vertex c.corner * (h - 1) =
      sign g.vertex c.first * (if (s.realizeVertex p g.vertex).1.val c.corner < q.val c.corner
        then 1 else 0)) := by
  have height : c.arcHeight p (g.face.realization (by decide) q) = q.val c.first / c.firstWeight p := by
    have vanish := along.2.2 c.last (by simp [c.corner_ne_last.symm,c.first_ne_last.symm])
    change q.val c.first / c.firstWeight p + q.val c.last / c.lastWeight p = _
    rw [vanish,zero_div,add_zero]
  have test : 1 < c.arcHeight p (g.face.realization (by decide) q) ↔ c.firstWeight p < q.val c.first := by
    rw [height,lt_div_iff₀ (c.firstWeight_pos p),one_mul]
  have neq : q.val c.first ≠ c.firstWeight p := fun eq =>
    off (by rw [height,eq,div_self (c.firstWeight_pos p).ne'])
  have posOnEdge : (s.realizeVertex p g.vertex).1.val ∈ simplex ({c.corner,c.first} : Finset V) := by
    refine ⟨(s.realizeVertex p g.vertex).1.property.1,(s.realizeVertex p g.vertex).1.property.2.1,?_⟩
    intro i hi
    exact vertex_coord_zero p _ (fun has => hi (c.firstEdge ▸ has))
  have qSum := side_coords_add c.corner_ne_first along
  have pSum := side_coords_add c.corner_ne_first posOnEdge
  change (s.realizeVertex p g.vertex).1.val c.corner + c.firstWeight p = 1 at pSum
  have testCorner : (s.realizeVertex p g.vertex).1.val c.corner < q.val c.corner ↔
      q.val c.first < c.firstWeight p := by
    constructor <;> intro h <;> linarith
  have reverse := orient.reverse g.vertex (by rw [c.firstEdge]; simp)
    (by rw [c.firstEdge]; simp) c.corner_ne_first
  dsimp only
  simp only [side,test,testCorner]
  refine ⟨trivial,?_⟩
  rcases lt_or_gt_of_ne neq with below | above
  · simp [below,not_lt_of_gt below,reverse]
  · simp [above,not_lt_of_gt above]

/-- There are no crossings on the side opposite the common corner. -/
theorem arcHeight_gt_one_on_opposite_edge (q : simplex g.face.base.val)
    (along : q.val ∈ simplex ({c.first,c.last} : Finset V)) :
    1 < c.arcHeight p (g.face.realization (by decide) q) := by
  have sum := side_coords_add c.first_ne_last along
  change 1 < q.val c.first / c.firstWeight p + q.val c.last / c.lastWeight p
  have a : q.val c.first ≤ q.val c.first / c.firstWeight p :=
    (le_div_iff₀ (c.firstWeight_pos p)).mpr
      (mul_le_of_le_one_right (q.property.1 c.first) (c.firstWeight_lt_one p).le)
  have b : q.val c.last ≤ q.val c.last / c.lastWeight p :=
    (le_div_iff₀ (c.lastWeight_pos p)).mpr
      (mul_le_of_le_one_right (q.property.1 c.last) (c.lastWeight_lt_one p).le)
  by_cases first : 0 < q.val c.first
  · have strict := (lt_div_iff₀ (c.firstWeight_pos p)).mpr
      (mul_lt_of_lt_one_right first (c.firstWeight_lt_one p))
    linarith
  · have last : 0 < q.val c.last := by linarith [le_of_not_gt first]
    have strict := (lt_div_iff₀ (c.lastWeight_pos p)).mpr
      (mul_lt_of_lt_one_right last (c.lastWeight_lt_one p))
    linarith

private theorem arcHeight_vertex_data {i : V} (hi : i ∈ g.face.base.val) :
    let h := c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi))
    h ≠ 1 ∧ side 1 h = (if i = c.corner then 0 else 1) := by
  have cases : i = c.corner ∨ i = c.first ∨ i = c.last := by
    simpa only [c.faceBase,Finset.mem_insert,Finset.mem_singleton] using hi
  change ((vertex K i).val c.first / c.firstWeight p + (vertex K i).val c.last / c.lastWeight p) ≠ 1 ∧
    side 1 ((vertex K i).val c.first / c.firstWeight p + (vertex K i).val c.last / c.lastWeight p) =
      (if i = c.corner then 0 else 1)
  rcases cases with rfl | rfl | rfl
  · simp [vertex,c.corner_ne_first.symm,c.corner_ne_last.symm,side]
  · have above : (1 : ℝ) < 1 / c.firstWeight p :=
      (lt_div_iff₀ (c.firstWeight_pos p)).mpr (by simpa using c.firstWeight_lt_one p)
    have zero : (vertex K c.first).val c.last = 0 := by simp [vertex,c.first_ne_last.symm]
    rw [vertex_coordinate_self,zero,zero_div,add_zero,ite_eq_right c.corner_ne_first.symm]
    exact ⟨ne_of_gt above,ite_eq_left above⟩
  · have above : (1 : ℝ) < 1 / c.lastWeight p :=
      (lt_div_iff₀ (c.lastWeight_pos p)).mpr (by simpa using c.lastWeight_lt_one p)
    have zero : (vertex K c.last).val c.first = 0 := by simp [vertex,c.first_ne_last]
    rw [vertex_coordinate_self,zero,zero_div,zero_add,ite_eq_right c.corner_ne_last.symm]
    exact ⟨ne_of_gt above,ite_eq_left above⟩

/-- The common corner is below the arc level and the other two vertices
are above it. -/
theorem arcHeight_vertex_comparison {i : V} (hi : i ∈ g.face.base.val) :
    let height := c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi))
    (height < 1 ↔ i = c.corner) ∧ (1 < height ↔ i ≠ c.corner) := by
  obtain ⟨different,side_eq⟩ := c.arcHeight_vertex_data p hi
  dsimp only at different side_eq ⊢
  by_cases corner : i = c.corner
  · have below : c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi)) < 1 := by
      by_contra! above
      have strict := lt_of_le_of_ne above different.symm
      unfold side at side_eq
      rw [if_pos strict,if_pos corner] at side_eq
      norm_num at side_eq
    exact ⟨⟨fun _ => corner,fun _ => below⟩,
      ⟨fun h => ((not_lt_of_gt below) h).elim,fun h => (h corner).elim⟩⟩
  · have above : 1 < c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi)) := by
      by_contra! below
      unfold side at side_eq
      rw [if_neg (not_lt_of_ge below),if_neg corner] at side_eq
      norm_num at side_eq
    exact ⟨⟨fun h => ((not_lt_of_gt above) h).elim,fun h => (corner h).elim⟩,
      ⟨fun _ => corner,fun _ => above⟩⟩

/-- Normalize the oriented side difference at any chosen vertex of the
crossed edge. The result uses only the order on that edge. -/
theorem oriented_side_on_source_edge {sign : P → V → ℤ} (orient : s.Coorientation sign)
    {i j : V} (different : i ≠ j) (ends : (s.edge g.vertex).base.val = {i,j})
    (hi : i ∈ g.face.base.val) (q : simplex g.face.base.val)
    (along : q.val ∈ simplex (s.edge g.vertex).base.val)
    (off : c.arcHeight p (g.face.realization (by decide) q) ≠ 1) :
    sign g.vertex c.corner *
        (side 1 (c.arcHeight p (g.face.realization (by decide) q)) -
          side 1 (c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi)))) =
      sign g.vertex i * (if (s.realizeVertex p g.vertex).1.val j < q.val j then 1 else 0) := by
  have first : i ∈ (s.edge g.vertex).base.val := by rw [ends]; simp
  have last : j ∈ (s.edge g.vertex).base.val := by rw [ends]; simp
  simp only [c.firstEdge,Finset.mem_insert,Finset.mem_singleton] at first last
  obtain ⟨fromCorner,fromOuter⟩ := c.oriented_side_on_first_edge p orient q (c.firstEdge ▸ along) off
  rw [(c.arcHeight_vertex_data p hi).2]
  rcases first with rfl | rfl <;> rcases last with rfl | rfl
  · exact (different rfl).elim
  · rw [show (if c.corner = c.corner then (0 : ℤ) else 1) = 0 from ite_eq_left rfl,sub_zero]
    exact fromCorner
  · simpa only [ite_eq_right c.corner_ne_first.symm] using fromOuter
  · exact (different rfl).elim

/-- Two incident triangles assign the same normalized contribution to
their arcs through the same pattern point on the shared edge. -/
theorem normalized_side_eq_of_same_edge_point {sign : P → V → ℤ} (orient : s.Coorientation sign)
    {g' : Germ (LiftIncidence v A) s.edge} (d : ArcCorners g') (same : g.vertex = g'.vertex)
    {i j : V} (different : i ≠ j) (ends : (s.edge g.vertex).base.val = {i,j})
    (hi : i ∈ g.face.base.val) (hi' : i ∈ g'.face.base.val)
    (q : simplex g.face.base.val) (q' : simplex g'.face.base.val) (coordinates : q.val = q'.val)
    (along : q.val ∈ simplex (s.edge g.vertex).base.val)
    (off : c.arcHeight p (g.face.realization (by decide) q) ≠ 1)
    (off' : d.arcHeight p (g'.face.realization (by decide) q') ≠ 1) :
    sign g.vertex c.corner *
        (side 1 (c.arcHeight p (g.face.realization (by decide) q)) -
          side 1 (c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi)))) =
      sign g'.vertex d.corner *
        (side 1 (d.arcHeight p (g'.face.realization (by decide) q')) -
          side 1 (d.arcHeight p (g'.face.realization (by decide) (faceVertex (K := K) hi')))) := by
  have ends' : (s.edge g'.vertex).base.val = {i,j} := by rwa [← same]
  have along' : q'.val ∈ simplex (s.edge g'.vertex).base.val := by rwa [← coordinates,← same]
  rw [c.oriented_side_on_source_edge p orient different ends hi q along off,
    d.oriented_side_on_source_edge p orient different ends' hi' q' along' off',same,coordinates]

private def liftedFaceVertex (i : g.face.base.val) : V × A := (i.val,g.face.sheet i)

/-- At the vertices of a lifted triangle, the oriented side difference
for one arc equals the contributions of its two endpoints to the directed edge. -/
theorem pairedPointCrossing_eq_sideDifference {sign : P → V → ℤ}
    (orient : s.Coorientation sign) (i j : g.face.base.val) :
    let x := liftedFaceVertex i
    let y := liftedFaceVertex j
    let F := fun k : g.face.base.val => c.arcHeight p
      (g.face.realization (by decide) (faceVertex (K := K) k.property))
    s.pointCrossing sign g.vertex x y + s.pointCrossing sign (s.other g).vertex x y =
      sign g.vertex c.corner * (side 1 (F j) - side 1 (F i)) := by
  classical
  let onFirst (k : g.face.base.val) := (s.edge g.vertex).HasVertex (liftedFaceVertex k)
  let onLast (k : g.face.base.val) := (s.edge (s.other g).vertex).HasVertex (liftedFaceVertex k)
  have edgeFirst (k : g.face.base.val) : onFirst k ↔ k.val = c.corner ∨ k.val = c.first := by
    have lift : g.face.HasVertex (liftedFaceVertex k) := ⟨k.property,rfl⟩
    have member : onFirst k ↔ k.val ∈ (s.edge g.vertex).base.val :=
      ⟨fun h => h.member, fun h => g.property.hasVertex_of_mem lift h⟩
    simpa only [c.firstEdge,Finset.mem_insert,Finset.mem_singleton] using member
  have edgeLast (k : g.face.base.val) : onLast k ↔ k.val = c.corner ∨ k.val = c.last := by
    have lift : g.face.HasVertex (liftedFaceVertex k) := ⟨k.property,rfl⟩
    have member : onLast k ↔ k.val ∈ (s.edge (s.other g).vertex).base.val :=
      ⟨fun h => h.member,fun h => (s.other_incidence g).hasVertex_of_mem lift h⟩
    simpa only [c.lastEdge,Finset.mem_insert,Finset.mem_singleton] using member
  have ci : c.corner ∈ (s.edge g.vertex).base.val := by rw [c.firstEdge]; simp
  have fi : c.first ∈ (s.edge g.vertex).base.val := by rw [c.firstEdge]; simp
  have cj : c.corner ∈ (s.edge (s.other g).vertex).base.val := by rw [c.lastEdge]; simp
  have lj : c.last ∈ (s.edge (s.other g).vertex).base.val := by rw [c.lastEdge]; simp
  have agree := (orient.across g ci cj).symm
  have reverseFirst := orient.reverse g.vertex ci fi c.corner_ne_first
  have reverseLast := (orient.reverse (s.other g).vertex cj lj c.corner_ne_last).trans (congrArg Neg.neg agree)
  have inTriangle (k : g.face.base.val) : k.val = c.corner ∨ k.val = c.first ∨ k.val = c.last := by
    simpa only [c.faceBase,Finset.mem_insert,Finset.mem_singleton] using k.property
  dsimp only
  rw [(c.arcHeight_vertex_data p j.property).2, (c.arcHeight_vertex_data p i.property).2]
  change (if onFirst i ∧ onFirst j ∧ i.val ≠ j.val then sign g.vertex i.val else 0) +
    (if onLast i ∧ onLast j ∧ i.val ≠ j.val then sign (s.other g).vertex i.val else 0) = _
  simp only [edgeFirst,edgeLast]
  rcases inTriangle i with hi | hi | hi <;> rcases inTriangle j with hj | hj | hj <;>
    simp [hi,hj,agree,reverseFirst,reverseLast,c.corner_ne_first,c.corner_ne_last,c.first_ne_last,
      c.corner_ne_first.symm,c.corner_ne_last.symm,c.first_ne_last.symm]

/-- A transverse path through a triangle between vertices has the same
signed count for one arc as the contributions on the corresponding
directed edge. -/
theorem signed_arc_count_eq_edge_contribution {sign : P → V → ℤ}
    (orient : s.Coorientation sign) (γ : C(ℝ, simplex g.face.base.val)) {l r : ℝ} (lr : l ≤ r)
    (i j : g.face.base.val) (start : γ l = faceVertex (K := K) i.property)
    (finish : γ r = faceVertex (K := K) j.property)
    (transverse : ∀ t ∈ Ioo l r, g.face.realization (by decide) (γ t) ∈ range (s.realizeArc p g) →
      TransverseAt (c.heightAlong p γ) 1 t) :
    ∃ hits : Finset ℝ,
      (∀ t, t ∈ hits ↔ t ∈ Ioo l r ∧ g.face.realization (by decide) (γ t) ∈ range (s.realizeArc p g)) ∧
      (∑ t ∈ hits, sign g.vertex c.corner * LevelCrossing.sign (c.heightAlong p γ) 1 t) =
        s.pointCrossing sign g.vertex (liftedFaceVertex i) (liftedFaceVertex j) +
        s.pointCrossing sign (s.other g).vertex (liftedFaceVertex i) (liftedFaceVertex j) := by
  have off (u : g.face.base.val) :
      g.face.realization (by decide) (faceVertex (K := K) u.property) ∉ range (s.realizeArc p g) :=
    fun hit => (c.arcHeight_vertex_data p u.property).1 ((c.arcHeight_eq_one_iff p _).mpr hit)
  obtain ⟨hits,listed,count⟩ := c.signed_arc_count_eq_endpoint_index (sign := sign) p γ lr
    ⟨by rw [start]; exact off i, by rw [finish]; exact off j⟩ transverse
  refine ⟨hits,listed,count.trans ?_⟩
  unfold index heightAlong
  rw [start,finish]
  exact (c.pairedPointCrossing_eq_sideDifference p orient i j).symm

end

end ArcCorners

section Edge

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Contribution of a pattern point to the partial crossing from an endpoint
of a lifted edge to a point on that edge. The coordinate at the starting
vertex decreases as one moves away from it. -/
noncomputable def edgePointOffset (s : NormalType (LiftIncidence v A) P)
    (p : P → Ioo (0 : ℝ) 1) (sign : P → V → ℤ)
    (e : LiftedCell v A 2) (i : e.base.val) (x : V → ℝ) (r : P) : ℤ := by
  classical
  exact if s.edge r = e ∧ x i.val < (s.realizeVertex p r).1.val i.val then sign r i.val else 0

namespace ArcCorners

variable {g : Germ (LiftIncidence v A) s.edge} (c : ArcCorners g)
variable (p : P → Ioo (0 : ℝ) 1) {sign : P → V → ℤ}

private theorem oriented_side_on_source_eq_offset (orient : s.Coorientation sign)
    {e : LiftedCell v A 2} (same : s.edge g.vertex = e) (i : e.base.val)
    (hi : i.val ∈ g.face.base.val) (q : simplex g.face.base.val) (along : q.val ∈ simplex e.base.val)
    (off : c.arcHeight p (g.face.realization (by decide) q) ≠ 1) :
    sign g.vertex c.corner *
      (side 1 (c.arcHeight p (g.face.realization (by decide) q)) -
        side 1 (c.arcHeight p (g.face.realization (by decide) (faceVertex (K := K) hi)))) =
      s.edgePointOffset p sign e i q.val g.vertex := by
  obtain ⟨j,ne,ends⟩ := edge_eq_pair_at e.base.property.2 i.property
  have atPattern : (s.realizeVertex p g.vertex).1.val ∈ simplex e.base.val := by
    refine ⟨(s.realizeVertex p g.vertex).1.property.1,(s.realizeVertex p g.vertex).1.property.2.1,?_⟩
    intro k hk
    exact vertex_coord_zero p g.vertex (same.symm ▸ hk)
  have qSum := side_coords_add ne (ends ▸ along)
  have pSum := side_coords_add ne (ends ▸ atPattern)
  have test : (s.realizeVertex p g.vertex).1.val j < q.val j ↔
      q.val i.val < (s.realizeVertex p g.vertex).1.val i.val := by
    constructor <;> intro h <;> linarith
  have sourceEnds : (s.edge g.vertex).base.val = {i.val,j} :=
    (congrArg (fun f : LiftedCell v A 2 => f.base.val) same).trans ends
  rw [c.oriented_side_on_source_edge p orient ne sourceEnds hi q (same.symm ▸ along) off]
  simp [edgePointOffset,same,test]

omit [Fintype V] [TopologicalSpace A] [DiscreteTopology A] in
private theorem opposite_edge_of_ne {e : LiftedCell v A 2} (inc : e.Incidence g.face)
    (first : s.edge g.vertex ≠ e) (last : s.edge (s.other g).vertex ≠ e) :
    e.base.val = {c.first,c.last} := by
  have noCorner : c.corner ∉ e.base.val := by
    intro inside
    obtain ⟨j,ne,ends⟩ := edge_eq_pair_at e.base.property.2 inside
    have hj : j ∈ e.base.val := by simp [ends]
    have atFace := inc.base_subset hj
    rw [c.faceBase,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at atFace
    rcases atFace with eq | eq | eq
    · exact ne eq.symm
    · exact first (LiftedCell.eq_of_same_base_incident (by decide) g.property inc
        (Subtype.ext (by rw [c.firstEdge,ends,eq])))
    · exact last (LiftedCell.eq_of_same_base_incident (by decide) (s.other_incidence g) inc
        (Subtype.ext (by rw [c.lastEdge,ends,eq])))
  refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by
    rw [e.base.property.2,Finset.card_pair c.first_ne_last])
  have inFace := inc.base_subset hu
  rw [c.faceBase,Finset.mem_insert] at inFace
  exact inFace.resolve_left (fun eq => noCorner (eq ▸ hu))

private theorem realization_eq_of_face_eq {f f' : LiftedCell v A 3} (eq : f = f')
    (x : simplex f.base.val) (y : simplex f'.base.val) (xy : x.val = y.val) :
    f.realization (by decide) x = f'.realization (by decide) y := by
  subst f'
  exact congrArg (f.realization (by decide)) (Subtype.ext xy)

/-- The oriented side change from a vertex to a point of an incident edge
is the sum of the partial edge contributions of the two ends of this arc.
An arc disjoint from that edge contributes zero. -/
theorem oriented_side_on_lifted_edge (orient : s.Coorientation sign)
    {e : LiftedCell v A 2} (inc : e.Incidence g.face) (i : e.base.val)
    (q : simplex g.face.base.val) (along : q.val ∈ simplex e.base.val)
    (off : c.arcHeight p (g.face.realization (by decide) q) ≠ 1) :
    sign g.vertex c.corner *
      (side 1 (c.arcHeight p (g.face.realization (by decide) q)) -
        side 1 (c.arcHeight p (g.face.realization (by decide)
          (faceVertex (K := K) (inc.base_subset i.property))))) =
      s.edgePointOffset p sign e i q.val g.vertex +
        s.edgePointOffset p sign e i q.val (s.other g).vertex := by
  classical
  have distinct := s.other_edge g
  by_cases first : s.edge g.vertex = e
  · have last : s.edge (s.other g).vertex ≠ e := fun h => distinct (h.trans first.symm)
    rw [c.oriented_side_on_source_eq_offset p orient first i (inc.base_subset i.property) q along off]
    simp [edgePointOffset,last]
  by_cases last : s.edge (s.other g).vertex = e
  · have hi : i.val ∈ (s.other g).face.base.val := by
      rw [s.other_face g]
      exact inc.base_subset i.property
    let q' : simplex (s.other g).face.base.val := ⟨q.val,by rw [s.other_face g]; exact q.property⟩
    have realized := realization_eq_of_face_eq (s.other_face g) q' q rfl
    have realizedVertex := realization_eq_of_face_eq (s.other_face g)
      (faceVertex (K := K) hi) (faceVertex (K := K) (inc.base_subset i.property)) rfl
    have hFirst : c.corner ∈ (s.edge g.vertex).base.val := by simp [c.firstEdge]
    have hLast : c.corner ∈ (s.edge (s.other g).vertex).base.val := by simp [c.lastEdge]
    have h := c.swap.oriented_side_on_source_eq_offset p orient last i hi q' along (by
      rwa [realized,c.arcHeight_swap])
    rw [realized,realizedVertex,c.arcHeight_swap,c.arcHeight_swap] at h
    change sign (s.other g).vertex c.corner * _ = _ at h
    rw [← orient.across g hFirst hLast] at h
    simpa [edgePointOffset,first,last,q'] using h
  · have opposite := c.opposite_edge_of_ne inc first last
    have hi : i.val ≠ c.corner := by
      have member := (congrArg (fun U : Finset V => i.val ∈ U) opposite).mp i.property
      rw [Finset.mem_insert,Finset.mem_singleton] at member
      rcases member with h | h
      · exact h.trans_ne c.corner_ne_first.symm
      · exact h.trans_ne c.corner_ne_last.symm
    rw [(c.arcHeight_vertex_data p (inc.base_subset i.property)).2,ite_eq_right hi,
      side,ite_eq_left (c.arcHeight_gt_one_on_opposite_edge p q (opposite ▸ along))]
    simp [edgePointOffset,first,last]

end ArcCorners

end Edge

section Face

variable [TopologicalSpace A] [DiscreteTopology A] [Finite P]

/-- For a transverse path inside a lifted triangle from one vertex to
another, summing signed arc intersections over its germs gives twice the
edge crossing. Each arc is indexed by its two germs. -/
theorem signedFaceCount_eq_twice_edgeCrossing (p : P → Ioo (0 : ℝ) 1)
    {sign : P → V → ℤ} (orient : s.Coorientation sign) (f : LiftedCell v A 3)
    (γ : C(ℝ, simplex f.base.val)) {l r : ℝ} (lr : l ≤ r)
    (i j : f.base.val) (start : γ l = faceVertex (K := K) i.property)
    (finish : γ r = faceVertex (K := K) j.property) :
    let path := fun t => f.realization (by decide) (γ t)
    let level := fun (g : s.faceGerms f) t => (arcCorners g.val).arcHeight p (path t)
    (∀ (g : s.faceGerms f) (t : ℝ), t ∈ Ioo l r → path t ∈ range (s.realizeArc p g.val) →
      TransverseAt (level g) 1 t) →
    ∃ hits : s.faceGerms f → Finset ℝ,
      (∀ (g : s.faceGerms f) (t : ℝ), t ∈ hits g ↔ t ∈ Ioo l r ∧ path t ∈ range (s.realizeArc p g.val)) ∧
      (∑ᶠ g : s.faceGerms f, ∑ t ∈ hits g,
        sign g.val.vertex (arcCorners g.val).corner * LevelCrossing.sign (level g) 1 t) =
        2 * s.signedEdgeCrossing sign (i.val,f.sheet i) (j.val,f.sheet j) := by
  classical
  let path := fun t => f.realization (by decide) (γ t)
  let level := fun (g : s.faceGerms f) t => (arcCorners g.val).arcHeight p (path t)
  let point (g : s.faceGerms f) :=
    s.pointCrossing sign g.val.vertex (i.val,f.sheet i) (j.val,f.sheet j)
  dsimp only
  intro transverse
  have perGerm (g : s.faceGerms f) :
      ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo l r ∧ path t ∈ range (s.realizeArc p g.val)) ∧
        (∑ t ∈ hits, sign g.val.vertex (arcCorners g.val).corner * LevelCrossing.sign (level g) 1 t) =
          point g + point ((s.pairFaceGerms f) g) := by
    rcases g with ⟨⟨⟨q,face⟩,inc⟩,eq⟩
    change face = f at eq
    subst face
    let g : Germ (LiftIncidence v A) s.edge := ⟨(q,f),inc⟩
    exact (arcCorners g).signed_arc_count_eq_edge_contribution p orient γ lr i j start finish
      (transverse ⟨g,rfl⟩)
  choose hits listed count using perGerm
  refine ⟨hits,listed,?_⟩
  have cancel := finsum_comp_equiv (s.pairFaceGerms f) (f := point)
  have total : s.signedEdgeCrossing sign (i.val,f.sheet i) (j.val,f.sheet j) =
      ∑ᶠ g : s.faceGerms f, point g :=
    s.signedEdgeCrossing_eq_faceGermSum sign ⟨i.property,rfl⟩ ⟨j.property,rfl⟩
  calc
    _ = ∑ᶠ g : s.faceGerms f, (point g + point ((s.pairFaceGerms f) g)) := finsum_congr count
    _ = _ := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),cancel,← total]
      ring

end Face

section CompactImage

variable [TopologicalSpace A] [DiscreteTopology A] [Finite P]

/-- The image of the realized pattern, including vertices that have no germs. -/
noncomputable def realizedPattern (p : P → Ioo (0 : ℝ) 1) : Set (v.TotalSpace (A := A)) :=
  range (s.realizeVertex p) ∪
    ⋃ g : Germ (LiftIncidence v A) s.edge, range (s.realizeArc p g)

theorem isCompact_realizedPattern (p : P → Ioo (0 : ℝ) 1) :
    IsCompact (realizedPattern (s := s) p) := by
  let _ : Finite (Germ (LiftIncidence v A) s.edge) := (LiftedCell.incidenceCover v A).finite_germs s
  exact (Set.finite_range _).isCompact.union (isCompact_iUnion (fun g =>
    isCompact_range (s.realizeArc p g).continuous))

/-- A continuous proper test path has a compact set of intersection
parameters with the realized finite pattern. -/
theorem isCompact_realizedPattern_hits (p : P → Ioo (0 : ℝ) 1)
    (γ : ContinuousMap ℝ (v.TotalSpace (A := A))) (proper : IsProperMap γ) :
    IsCompact (γ ⁻¹' realizedPattern (s := s) p) :=
  proper.isCompact_preimage (isCompact_realizedPattern p)

end CompactImage

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.arcCorners_nonempty
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.ArcCorners.arcHeight_eq_one_iff
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.ArcCorners.signed_arc_count_eq_endpoint_index
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.ArcCorners.normalized_side_eq_of_same_edge_point
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.ArcCorners.signed_arc_count_eq_edge_contribution
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.signedFaceCount_eq_twice_edgeCrossing
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.isCompact_realizedPattern_hits
