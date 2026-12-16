import WellNestedWordProblem.AnnulusSplitting.TrackLevel

/-! Rescaling the two sets of barycentric weights in a mixed lifted face. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackRescaling : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable (S : Set (V × Geometry.Schreier.Vertex a))

/-- The open set consisting of the points of height strictly between zero and one. -/
def cutInterior : Set (CosetCover v a) :=
  height v a S ⁻¹' Ioo (0 : ℝ) 1

theorem isOpen_cutInterior : IsOpen (cutInterior v a S) :=
  isOpen_Ioo.preimage (continuous_height v a S)

/-- Change the total mass of the vertices in the cut to the target height,
retaining the ratios within each of the two parts. -/
def rescaleCoord (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) (i : V) : ℝ :=
  open Classical in
  if vertexAt v a p.val i ∈ S then
    p.val.1.val i * (t.val / height v a S p.val)
  else p.val.1.val i * ((1 - t.val) / (1 - height v a S p.val))

theorem rescaleCoord_eq_sum (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) (i : V) :
    rescaleCoord v a S p t i =
      p.val.1.val i * (cutValue S (vertexAt v a p.val i) : ℝ) * (t.val / height v a S p.val) +
      p.val.1.val i * (1 - (cutValue S (vertexAt v a p.val i) : ℝ)) *
        ((1 - t.val) / (1 - height v a S p.val)) := by
  classical
  by_cases inside : vertexAt v a p.val i ∈ S <;> simp [rescaleCoord, cutValue, inside]

private theorem rescaleCoord_nonneg (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) (i : V) :
    0 ≤ rescaleCoord v a S p t i := by
  unfold rescaleCoord
  split
  · exact mul_nonneg (p.val.1.property.1 i) (div_nonneg t.property.1.le p.property.1.le)
  · exact mul_nonneg (p.val.1.property.1 i)
      (div_nonneg (sub_nonneg.mpr t.property.2.le) (sub_nonneg.mpr p.property.2.le))

theorem rescaleCoord_pos_iff (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) (i : V) :
    0 < rescaleCoord v a S p t i ↔ 0 < p.val.1.val i := by
  unfold rescaleCoord
  split
  · exact mul_pos_iff_of_pos_right (div_pos t.property.1 p.property.1)
  · exact mul_pos_iff_of_pos_right (div_pos (sub_pos.mpr t.property.2) (sub_pos.mpr p.property.2))

private theorem sum_complement (p : CosetCover v a) :
    ∑ i : V, p.1.val i * (1 - (cutValue S (vertexAt v a p i) : ℝ)) = 1 - height v a S p := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, p.1.property.2.1]
  rfl

private theorem sum_rescaleCoord (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) :
    ∑ i : V, rescaleCoord v a S p t i = 1 := by
  simp only [rescaleCoord_eq_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_complement]
  change height v a S p.val * (t.val / height v a S p.val) +
    (1 - height v a S p.val) * ((1 - t.val) / (1 - height v a S p.val)) = 1
  have h0 := p.property.1.ne'
  have h1 := (sub_pos.mpr p.property.2).ne'
  have cancel (x y : ℝ) (hx : x ≠ 0) : x * (y / x) = y := by
    rw [← mul_div_assoc, mul_comm x y, mul_div_cancel_right₀ _ hx]
  rw [cancel _ _ h0, cancel _ _ h1]
  ring

/-- The projected point after changing the height, in the original support face. -/
def rescaledBase (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) : Carrier K :=
  ⟨rescaleCoord v a S p t,rescaleCoord_nonneg v a S p t,sum_rescaleCoord v a S p t,
    positiveSupport v a p.val,positiveSupport_face v a p.val,fun i hi =>
      le_antisymm (le_of_not_gt (fun h =>
        hi ((mem_positiveSupport v a).mpr ((rescaleCoord_pos_iff v a S p t i).mp h))))
        (rescaleCoord_nonneg v a S p t i)⟩

theorem rescaledBase_mem_openStar (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) (i : V) :
    rescaledBase v a S p t ∈ openStar K i ↔ p.val.1 ∈ openStar K i :=
  rescaleCoord_pos_iff v a S p t i

/-- Extend the coordinate rescaling to the cover, keeping the original sheet. -/
def rescaledPoint (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) : CosetCover v a :=
  let Z := v.core (A := Geometry.Schreier.Vertex a)
  let i := Z.indexAt p.val.1
  (Z.localTriv i).toOpenPartialHomeomorph.symm (rescaledBase v a S p t, v.sheetAt p.val i)

theorem rescaledPoint_base (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) :
    (rescaledPoint v a S p t).1 = rescaledBase v a S p t := rfl

theorem rescaledPoint_sheet (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) {i : V}
    (hi : p.val.1 ∈ openStar K i) :
    v.sheetAt (rescaledPoint v a S p t) i = v.sheetAt p.val i := by
  let Z := v.core (A := Geometry.Schreier.Vertex a)
  let j := Z.indexAt p.val.1
  let e := (Z.localTriv j).toOpenPartialHomeomorph
  have hj : p.val.1 ∈ openStar K j := Z.mem_baseSet_at p.val.1
  have newj := (rescaledBase_mem_openStar v a S p t j).mpr hj
  have newi := (rescaledBase_mem_openStar v a S p t i).mpr hi
  have target : (rescaledBase v a S p t, v.sheetAt p.val j) ∈ e.target :=
    (Z.localTriv j).mem_target.mpr newj
  have roundTrip := e.right_inv target
  have second := congrArg (fun x : Carrier K × Geometry.Schreier.Vertex a => x.2) roundTrip
  have ej : v.sheetAt (rescaledPoint v a S p t) j = v.sheetAt p.val j := second
  rw [v.sheetAt_chart (p := rescaledPoint v a S p t) newj newi, ej, ← v.sheetAt_chart hj hi]

theorem rescaledPoint_eq_in_chart (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) {i : V}
    (hi : p.val.1 ∈ openStar K i) :
    rescaledPoint v a S p t =
      ((v.core (A := Geometry.Schreier.Vertex a)).localTriv i).toOpenPartialHomeomorph.symm
        (rescaledBase v a S p t, v.sheetAt p.val i) := by
  let e := ((v.core (A := Geometry.Schreier.Vertex a)).localTriv i).toOpenPartialHomeomorph
  have hi' := (rescaledBase_mem_openStar v a S p t i).mpr hi
  have base : (rescaledPoint v a S p t).1 =
      (e.symm (rescaledBase v a S p t, v.sheetAt p.val i)).1 := rfl
  refine v.eq_of_base_and_sheet (i := i) hi' base ?_
  have target : (rescaledBase v a S p t, v.sheetAt p.val i) ∈ e.target :=
    ((v.core (A := Geometry.Schreier.Vertex a)).localTriv i).mem_target.mpr hi'
  have roundTrip := e.right_inv target
  have second := congrArg (fun x : Carrier K × Geometry.Schreier.Vertex a => x.2) roundTrip
  exact (rescaledPoint_sheet v a S p t hi).trans second.symm

theorem height_rescaledPoint (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) :
    height v a S (rescaledPoint v a S p t) = t.val := by
  classical
  change (∑ i : V, rescaleCoord v a S p t i *
    (cutValue S (vertexAt v a (rescaledPoint v a S p t) i) : ℝ)) = _
  calc
    _ = ∑ i : V, (p.val.1.val i * (cutValue S (vertexAt v a p.val i) : ℝ)) *
      (t.val / height v a S p.val) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases pos : 0 < p.val.1.val i
        · have eq : vertexAt v a (rescaledPoint v a S p t) i = vertexAt v a p.val i :=
            Prod.ext rfl (rescaledPoint_sheet v a S p t pos)
          rw [eq]
          by_cases inside : vertexAt v a p.val i ∈ S <;> simp [rescaleCoord, cutValue, inside]
        · have zero : p.val.1.val i = 0 := le_antisymm (le_of_not_gt pos) (p.val.1.property.1 i)
          simp [rescaleCoord_eq_sum, zero]
    _ = _ := by
      rw [← Finset.sum_mul]
      change height v a S p.val * (t.val / height v a S p.val) = t.val
      rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ p.property.1.ne']

theorem rescaledPoint_mem_interior (p : cutInterior v a S) (t : Ioo (0 : ℝ) 1) :
    rescaledPoint v a S p t ∈ cutInterior v a S := by
  change height v a S (rescaledPoint v a S p t) ∈ Ioo (0 : ℝ) 1
  rw [height_rescaledPoint]
  exact t.property

theorem rescaledPoint_at_height (p : cutInterior v a S) :
    rescaledPoint v a S p ⟨height v a S p.val, p.property⟩ = p.val := by
  classical
  let i := (v.core (A := Geometry.Schreier.Vertex a)).indexAt p.val.1
  have hi : p.val.1 ∈ openStar K i := (v.core (A := Geometry.Schreier.Vertex a)).mem_baseSet_at p.val.1
  have base : rescaledBase v a S p ⟨height v a S p.val, p.property⟩ = p.val.1 := by
    apply Subtype.ext (funext fun j => ?_)
    change rescaleCoord v a S p _ j = p.val.1.val j
    by_cases inside : vertexAt v a p.val j ∈ S <;>
      simp [rescaleCoord,inside,div_self p.property.1.ne',div_self (sub_pos.mpr p.property.2).ne']
  exact v.eq_of_base_and_sheet ((rescaledBase_mem_openStar v a S p _ i).mpr hi)
    base (rescaledPoint_sheet v a S p _ hi)

theorem rescaledPoint_rescale (p : cutInterior v a S) (t r : Ioo (0 : ℝ) 1) :
    rescaledPoint v a S ⟨rescaledPoint v a S p t,rescaledPoint_mem_interior v a S p t⟩ r =
      rescaledPoint v a S p r := by
  classical
  let q : cutInterior v a S := ⟨rescaledPoint v a S p t,rescaledPoint_mem_interior v a S p t⟩
  let i := (v.core (A := Geometry.Schreier.Vertex a)).indexAt p.val.1
  have hi : p.val.1 ∈ openStar K i := (v.core (A := Geometry.Schreier.Vertex a)).mem_baseSet_at p.val.1
  have qi : q.val.1 ∈ openStar K i := (rescaledBase_mem_openStar v a S p t i).mpr hi
  have base : rescaledBase v a S q r = rescaledBase v a S p r := by
    apply Subtype.ext (funext fun j => ?_)
    change rescaleCoord v a S q r j = rescaleCoord v a S p r j
    by_cases pos : 0 < p.val.1.val j
    · have eq : vertexAt v a q.val j = vertexAt v a p.val j :=
        Prod.ext rfl (rescaledPoint_sheet v a S p t pos)
      have coord : q.val.1.val j = rescaleCoord v a S p t j := rfl
      have hq : height v a S q.val = t.val := height_rescaledPoint v a S p t
      unfold rescaleCoord
      rw [eq,coord,hq]
      by_cases inside : vertexAt v a p.val j ∈ S
      · simp only [inside, ite_true, rescaleCoord]
        field_simp [p.property.1.ne',t.property.1.ne']
      · simp only [inside, ite_false, rescaleCoord]
        field_simp [(sub_pos.mpr p.property.2).ne',(sub_pos.mpr t.property.2).ne']
    · have zero : p.val.1.val j = 0 := le_antisymm (le_of_not_gt pos) (p.val.1.property.1 j)
      have qzero : q.val.1.val j = 0 := by
        change rescaleCoord v a S p t j = 0
        simp [rescaleCoord_eq_sum, zero]
      simp [rescaleCoord_eq_sum, zero, qzero]
  exact v.eq_of_base_and_sheet ((rescaledBase_mem_openStar v a S q r i).mpr qi)
    base ((rescaledPoint_sheet v a S q r qi).trans
      ((rescaledPoint_sheet v a S p t hi).trans (rescaledPoint_sheet v a S p r hi).symm))

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
