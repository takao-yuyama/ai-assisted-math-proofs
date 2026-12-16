import WellNestedWordProblem.AnnulusSplitting.TraceCells
import WellNestedWordProblem.AnnulusSplitting.ArcHalfplanes
import WellNestedWordProblem.AnnulusSplitting.CutTrackIntersection

/-! In each closed triangle a positioned cut has an affine signed level.
Its zero set is the geodesic trace and the signs at vertices are their
original colours. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPositionedCutFace {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a S → EdgePosition)

local notation "T" => cutNormalType v a S
local notation "P" => projectivePositions (fun e => cutCoordinate v a e (p e))

/-- The affine arc level, with positive sign on the side of the inside vertices. -/
def cutGermLevel (g : CutGerm v a S) (z : CosetCover v a) : ℝ :=
  (cutEndpointSign v a S g.vertex (arcCorners g).corner : ℝ) *
    ((arcCorners g).arcHeight P z - 1)

theorem cutGermLevel_other (g : CutGerm v a S) (z : CosetCover v a) :
    cutGermLevel v a p ((T).other g) z = cutGermLevel v a p g z := by
  have data := paired_arc_crossing_data P (cutNormalType_coorientation v a S) g
  unfold cutGermLevel
  rw [data.1,data.2]

private theorem cutGermLevel_eq_zero_iff (g : CutGerm v a S) (z : CosetCover v a) :
    cutGermLevel v a p g z = 0 ↔ (arcCorners g).arcHeight P z = 1 := by
  let c := arcCorners g
  have edge : c.corner ∈ ((T).edge g.vertex).base.val := by rw [c.firstEdge]; simp
  have sign := (cutNormalType_coorientation v a S).unit g.vertex edge
  change (cutEndpointSign v a S g.vertex c.corner : ℝ) * (c.arcHeight P z - 1) = 0 ↔ c.arcHeight P z = 1
  rcases sign with one | negOne
  · simp only [one,Int.cast_one,one_mul,sub_eq_zero]
  · simp only [negOne,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_eq_zero,sub_eq_zero]

omit [Fintype V] in
private theorem opposite_face_colours {g : CutGerm v a S} {e : CutEdge v a S}
    (inc : (cutEdgeCell v a S e).Incidence g.face) {i j : g.face.base.val}
    (ie : i.val ∈ (cutEdgeCell v a S e).base.val) (je : j.val ∈ (cutEdgeCell v a S e).base.val)
    (different : i.val ≠ j.val) :
    liftedCellVertex v a g.face i ∈ S ↔ liftedCellVertex v a g.face j ∉ S := by
  have left := inc.hasVertex_of_mem (show g.face.HasVertex (liftedCellVertex v a g.face i) from ⟨i.property,rfl⟩) ie
  have right := inc.hasVertex_of_mem (show g.face.HasVertex (liftedCellVertex v a g.face j) from ⟨j.property,rfl⟩) je
  have reverse := (cutNormalType_coorientation v a S).reverse e ie je different
  change cutEndpointSign v a S e j.val = - cutEndpointSign v a S e i.val at reverse
  have signI := cutEndpointSign_at v a S left
  have signJ := cutEndpointSign_at v a S right
  change cutEndpointSign v a S e i.val = _ at signI
  change cutEndpointSign v a S e j.val = _ at signJ
  rw [signI,signJ] at reverse
  by_cases hi : liftedCellVertex v a g.face i ∈ S <;>
    by_cases hj : liftedCellVertex v a g.face j ∈ S <;> simp_all [cutValue]

private theorem cutGermLevel_vertex (g : CutGerm v a S) (i : g.face.base.val) :
    let z := g.face.realization (by decide) (faceVertex (K := K) i.property)
    (0 < cutGermLevel v a p g z ↔ liftedCellVertex v a g.face i ∈ S) ∧
      (cutGermLevel v a p g z < 0 ↔ liftedCellVertex v a g.face i ∉ S) := by
  let c := arcCorners g
  let j : g.face.base.val := ⟨c.corner,by rw [c.faceBase]; simp⟩
  have jEdge : j.val ∈ (cutEdgeCell v a S g.vertex).base.val := by
    change c.corner ∈ ((T).edge g.vertex).base.val
    rw [c.firstEdge]
    simp
  have atCorner := g.property.hasVertex_of_mem
    (show g.face.HasVertex (liftedCellVertex v a g.face j) from ⟨j.property,rfl⟩) jEdge
  have sign := cutEndpointSign_at v a S atCorner
  change cutEndpointSign v a S g.vertex c.corner = _ at sign
  have order := c.arcHeight_vertex_comparison P i.property
  dsimp only at order ⊢
  change (0 < (cutEndpointSign v a S g.vertex c.corner : ℝ) *
    (c.arcHeight P _ - 1) ↔ _) ∧
    ((cutEndpointSign v a S g.vertex c.corner : ℝ) * (c.arcHeight P _ - 1) < 0 ↔ _)
  rw [sign]
  by_cases same : i.val = c.corner
  · have ij : i = j := Subtype.ext same
    have colour : liftedCellVertex v a g.face i ∈ S ↔ liftedCellVertex v a g.face j ∈ S := by rw [ij]
    have below := order.1.mpr same
    have above := not_lt_of_gt below
    by_cases selected : liftedCellVertex v a g.face j ∈ S
    all_goals simp [cutValue,selected,colour,below,above,sub_pos,sub_neg]
  · have possibilities : i.val = c.first ∨ i.val = c.last := by
      have member := (congrArg (fun cell : Finset V => i.val ∈ cell) c.faceBase).mp i.property
      rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at member
      exact member.resolve_left same
    have colours : liftedCellVertex v a g.face i ∈ S ↔ liftedCellVertex v a g.face j ∉ S := by
      rcases possibilities with first | last
      · have firstEdge : i.val ∈ ((T).edge g.vertex).base.val := by rw [c.firstEdge,first]; simp
        exact opposite_face_colours v a g.property firstEdge jEdge same
      · have lastEdge : i.val ∈ ((T).edge ((T).other g).vertex).base.val := by rw [c.lastEdge,last]; simp
        have jLast : j.val ∈ ((T).edge ((T).other g).vertex).base.val := by
          change c.corner ∈ ((T).edge ((T).other g).vertex).base.val
          rw [c.lastEdge]
          simp
        exact opposite_face_colours v a ((T).other_incidence g) lastEdge jLast same
    have above := order.2.mpr same
    have below := not_lt_of_gt above
    by_cases selected : liftedCellVertex v a g.face j ∈ S
    all_goals simp [cutValue,selected,colours,above,below,sub_pos,sub_neg]

/-- A face with a cut arc inherits its signed affine level. The remaining
faces have constant level determined by their common colour. -/
def cutFaceLevel (f : CoverCell v a 3) (x : simplex f.base.val) : ℝ :=
  open Classical in
  if present : Nonempty ((T).faceGerms f) then
    cutGermLevel v a p (Classical.choice present).val (f.realization (by decide) x)
  else if ∀ i : f.base.val, liftedCellVertex v a f i ∈ S then 1 else -1

theorem cutFaceLevel_of_germ {f : CoverCell v a 3} (x : simplex f.base.val) (g : (T).faceGerms f) :
    cutFaceLevel v a p f x = cutGermLevel v a p g.val (f.realization (by decide) x) := by
  classical
  have present : Nonempty ((T).faceGerms f) := ⟨g⟩
  rw [cutFaceLevel,dite_eq_left present]
  let h := Classical.choice present
  have same : g.val.face = h.val.face := g.property.trans h.property.symm
  rcases cutGerm_eq_or_other_of_same_face v a S h.val g.val same with eq | eq
  · rw [eq]
  · rw [eq,cutGermLevel_other]

theorem continuous_cutFaceLevel (f : CoverCell v a 3) : Continuous (cutFaceLevel v a p f) := by
  classical
  by_cases present : Nonempty ((T).faceGerms f)
  · let g := Classical.choice present
    have affine : cutFaceLevel v a p f = fun x =>
        cutGermLevel v a p g.val (f.realization (by decide) x) :=
      funext fun x => cutFaceLevel_of_germ v a p x g
    rw [affine]
    exact continuous_const.mul ((((arcCorners g.val).arcHeight P).continuous.comp
      (f.realization (by decide)).continuous).sub continuous_const)
  · have constant : cutFaceLevel v a p f = fun _ =>
        if ∀ i : f.base.val, liftedCellVertex v a f i ∈ S then 1 else -1 := by
      funext x
      unfold cutFaceLevel
      rw [dite_eq_right present]
    rw [constant]
    exact continuous_const

omit [Fintype V] in
private theorem uniform_of_no_cutGerm {f : CoverCell v a 3} (none : ¬ Nonempty ((T).faceGerms f))
    (i j : f.base.val) : liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f j ∈ S := by
  constructor
  · intro inside
    by_contra outside
    exact none ⟨⟨⟨(faceCrossingEdge v a S inside outside,f),
      faceCrossingEdge_incident v a S inside outside⟩,rfl⟩⟩
  · intro inside
    by_contra outside
    exact none ⟨⟨⟨(faceCrossingEdge v a S inside outside,f),
      faceCrossingEdge_incident v a S inside outside⟩,rfl⟩⟩

/-- The signs of the face level recover the colours of its vertices. -/
theorem cutFaceLevel_vertex (f : CoverCell v a 3) (i : f.base.val) :
    let h := cutFaceLevel v a p f (faceVertex (K := K) i.property)
    (0 < h ↔ liftedCellVertex v a f i ∈ S) ∧ (h < 0 ↔ liftedCellVertex v a f i ∉ S) := by
  classical
  dsimp only
  by_cases present : Nonempty ((T).faceGerms f)
  · obtain ⟨⟨g,h⟩⟩ := present
    subst f
    rw [cutFaceLevel_of_germ v a p _ ⟨g,rfl⟩]
    exact cutGermLevel_vertex v a p g i
  · rw [cutFaceLevel,dite_eq_right present]
    have colours : (∀ j : f.base.val, liftedCellVertex v a f j ∈ S) ↔ liftedCellVertex v a f i ∈ S :=
      ⟨fun h => h i,fun hi j => (uniform_of_no_cutGerm v a present i j).mp hi⟩
    split_ifs with h
    · have inside := colours.mp h
      norm_num [inside]
    · have outside := mt colours.mpr h
      norm_num [outside]

/-- In a crossed triangle the zero level is the arc of either germ. -/
theorem cutFaceLevel_eq_zero_iff_mem_germ {f : CoverCell v a 3} (g : (T).faceGerms f)
    (x : simplex f.base.val) : cutFaceLevel v a p f x = 0 ↔
      f.realization (by decide) x ∈ range ((T).realizeArc P g.val) := by
  rw [cutFaceLevel_of_germ v a p x g,cutGermLevel_eq_zero_iff]
  exact (T).faceGerm_arcHeight_eq_one_iff P f g x

/-- The geodesic trace is exactly the zero level on each closed triangle. -/
theorem cutFaceLevel_eq_zero_iff (f : CoverCell v a 3) (x : simplex f.base.val) :
    cutFaceLevel v a p f x = 0 ↔ f.realization (by decide) x ∈ cutGeodesicTrace v a p := by
  classical
  rw [cutGeodesicTrace_eq_projective_trace,(T).mem_trace_iff_faceGerm_hit P f x]
  constructor
  · intro zero
    by_cases present : Nonempty ((T).faceGerms f)
    · let g := Classical.choice present
      exact ⟨g,(cutFaceLevel_eq_zero_iff_mem_germ v a p g x).mp zero⟩
    · rw [cutFaceLevel,dite_eq_right present] at zero
      split_ifs at zero <;> norm_num at zero
  · rintro ⟨g,hit⟩
    exact (cutFaceLevel_eq_zero_iff_mem_germ v a p g x).mpr hit

/-- The signed level interpolates linearly along straight paths within
the face. -/
theorem cutFaceLevel_simplexPath (f : CoverCell v a 3) (x y : simplex f.base.val) (t : unitInterval) :
    cutFaceLevel v a p f (simplexPath x y t) =
      (1 - (t : ℝ)) * cutFaceLevel v a p f x + (t : ℝ) * cutFaceLevel v a p f y := by
  classical
  by_cases present : Nonempty ((T).faceGerms f)
  · let g := Classical.choice present
    simp only [cutFaceLevel_of_germ v a p _ g,cutGermLevel,
      (arcCorners g.val).arcHeight_simplexPath P g.property]
    ring
  · simp only [cutFaceLevel,dite_eq_right present]
    split_ifs <;> ring

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_vertex
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_eq_zero_iff
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_simplexPath
