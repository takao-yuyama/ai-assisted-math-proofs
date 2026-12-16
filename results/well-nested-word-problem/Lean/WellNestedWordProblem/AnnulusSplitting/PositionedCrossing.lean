import WellNestedWordProblem.AnnulusSplitting.CutDifferenceComponents
import WellNestedWordProblem.AnnulusSplitting.GeodesicCompatibility
import WellNestedWordProblem.AnnulusSplitting.LocalCutOrientation

/-! Locate a transverse crossing in the geometric traces and in the
closure of a corresponding component of their complement. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WNExternal.OpenAI.Polyhedron WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPositionedCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)

theorem faceCoordinates_injOn (f : Cell K 3) :
    Set.InjOn (faceCoordinates f) (simplex f.val) := by
  intro x hx y hy eq
  have selected (c : Corner) :
      x ((triangleCorners f).symm c).val = y ((triangleCorners f).symm c).val := by
    cases c
    · exact congrArg Prod.fst eq
    · exact congrArg (fun z : Coordinates => z.2.1) eq
    · exact congrArg (fun z : Coordinates => z.2.2) eq
  funext i
  by_cases member : i ∈ f.val
  · simpa only [Equiv.symm_apply_apply] using selected (triangleCorners f ⟨i,member⟩)
  · rw [hx.2.2 i member,hy.2.2 i member]

/-- The two geodesic traces meet at the point detected by the
opposite-side determinants. -/
theorem cutFaceChordsCross.exists_projective_trace_point_active {f : CoverCell v a 3}
    (cross : cutFaceChordsCross v a pA pB f) :
    ∃ q : simplex f.base.val,
      f.realization (by decide) q ∈ cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB ∧
      ∀ i : f.base.val, activeVertex v a (f.realization (by decide) q) (liftedCellVertex v a f i) := by
  obtain ⟨g,h,gf,hf,crossing⟩ := cross
  obtain ⟨r,s,hr,hs,meeting,_⟩ := crossing.exists_transverse_meeting
  let t : unitInterval := ⟨r,hr.1.le,hr.2.le⟩
  let u : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
  let TA := cutNormalType v a A
  let TB := cutNormalType v a B
  let posA := fun e => cutCoordinate v a e (pA e)
  let posB := fun e => cutCoordinate v a e (pB e)
  let zA := TA.realizeArc (projectivePositions posA) g t
  let zB := TB.realizeArc (projectivePositions posB) h u
  obtain ⟨x,memA⟩ := TA.realizeArc_mem_realization (projectivePositions posA) g gf t
  obtain ⟨y,memB⟩ := TB.realizeArc_mem_realization (projectivePositions posB) h hf u
  have chartA := realizeArc_projective_coordinates posA g t
  have chartB := realizeArc_projective_coordinates posB h u
  rw [gf] at chartA
  rw [hf] at chartB
  have equal : faceCoordinates f.base zA.1.val = faceCoordinates f.base zB.1.val :=
    chartA.trans (meeting.trans chartB.symm)
  have x_eq_y : x = y := Subtype.ext (faceCoordinates_injOn f.base x.property y.property
    ((congrArg (fun z : CosetCover v a => faceCoordinates f.base z.1.val) memA).trans
      (equal.trans (congrArg (fun z : CosetCover v a => faceCoordinates f.base z.1.val) memB).symm)))
  subst y
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · rw [cutGeodesicTrace_eq_projective_trace,memA]
    exact Or.inr ⟨g,t,hr,rfl⟩
  · rw [cutGeodesicTrace_eq_projective_trace,memB]
    exact Or.inr ⟨h,u,hs,rfl⟩
  · intro i
    rw [memA]
    exact realizedArc_active v a pA g hr (gf.symm ▸ ⟨i.property,rfl⟩)

theorem cutFaceChordsCross.exists_projective_trace_point {f : CoverCell v a 3}
    (cross : cutFaceChordsCross v a pA pB f) :
    ∃ q : simplex f.base.val, f.realization (by decide) q ∈ cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB := by
  obtain ⟨q,hit,_⟩ := cutFaceChordsCross.exists_projective_trace_point_active v a pA pB cross
  exact ⟨q,hit⟩

/-- In a two-dimensional cover, the open stars of all three lifted
vertices of a face intersect only in the interior of that lifted face. -/
theorem mem_face_of_all_vertices_active (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {f : CoverCell v a 3} {y : CosetCover v a}
    (active : ∀ i : f.base.val, activeVertex v a y (liftedCellVertex v a f i)) :
    y ∈ range (f.realization (by decide)) := by
  have inc : f.base.val ⊆ positiveSupport v a y := fun i hi =>
    (mem_positiveSupport v a).mpr (active ⟨i,hi⟩).1
  have eq : f.base.val = positiveSupport v a y :=
    Finset.eq_of_subset_of_card_le inc (by rw [f.base.property.2]; exact dim _ (positiveSupport_face v a y))
  let q : simplex f.base.val := ⟨y.1.val,by rw [eq]; exact point_mem_supportSimplex v a y⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)
  have atI := active ⟨i,hi⟩
  exact ⟨q,v.eq_of_base_and_sheet atI.1 rfl
    ((f.sheetAt_realization (by decide) q ⟨i,hi⟩).trans atI.2.symm)⟩

/-- Reversing the cut exchanges the labels of its two geometric sides. -/
theorem cutGeodesicSide_subset_reverse (dim : ∀ F ∈ K.faces, F.card ≤ 3) (inside : Bool) :
    cutGeodesicSide v a pA inside ⊆
      cutGeodesicSide v a (fun e => DirectedSide.reversePosition (pA (flipCutEdge v a A e))) (!inside) := by
  intro y hy
  let rev := fun e => DirectedSide.reversePosition (pA (flipCutEdge v a A e))
  obtain ⟨u,inSide,joined⟩ := exists_joinedIn_cutGeodesicSide_vertex v a pA inside hy
  let path := joined.somePath
  have outside : range path ⊆ (cutGeodesicTrace v a rev)ᶜ := by
    rw [show cutGeodesicTrace v a rev = cutGeodesicTrace v a pA from cutGeodesicTrace_complement v a pA]
    rintro _ ⟨t,rfl⟩
    exact cutGeodesicSide_subset_compl v a pA inside (joined.somePath_mem t)
  obtain ⟨side,belongs⟩ := exists_cutGeodesicSide_of_preconnected v a rev dim
    (isConnected_range path.continuous).2 outside
  have opposite : u ∈ cutVertexSide a Aᶜ (!inside) := by
    cases inside <;> simpa [cutVertexSide] using inSide
  have target := (vertex_mem_cutGeodesicSide_iff v a rev (!inside) u).mpr opposite
  have target' := belongs ⟨1,path.target⟩
  have orientation : side = !inside := by
    have disjoint := Set.disjoint_left.mp (disjoint_cutGeodesicSides v a rev)
    cases side <;> cases inside
    · exact (disjoint target target').elim
    · rfl
    · rfl
    · exact (disjoint target' target).elim
  exact orientation ▸ belongs ⟨0,path.source⟩

variable {A₁ B₁ : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (qA : CutEdge v 1 A₁ → EdgePosition) (qB : CutEdge v 1 B₁ → EdgePosition)

local notation "Ω" => (cutGeodesicTrace v 1 qA ∪ cutGeodesicTrace v 1 qB)ᶜ

/-- The selected region in a face approaches any point on both arcs
in that face. The open segment from the intersection to an interior
point of the region stays in the same component. -/
theorem mem_closure_complement_component_of_triangleIntersection {f : CoverCell v (1 : G) 3}
    {z : simplex f.base.val}
    (hit : f.realization (by decide) z ∈ cutGeodesicTrace v 1 qA ∩ cutGeodesicTrace v 1 qB)
    {x : CosetCover v (1 : G)} (hx : x ∈ cutDifferenceInTriangle v qA qB f) :
    f.realization (by decide) z ∈ closure (connectedComponentIn Ω x) := by
  obtain ⟨w,wa,wb,rfl⟩ := hx
  have hx : f.realization (by decide) w ∈ cutDifferenceInTriangle v qA qB f := ⟨w,wa,wb,rfl⟩
  have inside := cutDifferenceInTriangle_subset_complement v qA qB hx
  have connected : pathComponentIn Ω (f.realization (by decide) w) ⊆
      connectedComponentIn Ω (f.realization (by decide) w) :=
    (isPathConnected_pathComponentIn inside).isConnected.2.subset_connectedComponentIn
      (mem_pathComponentIn_self inside) pathComponentIn_subset
  have zeroA := (cutFaceLevel_eq_zero_iff v 1 qA f z).mpr hit.1
  have zeroB := (cutFaceLevel_eq_zero_iff v 1 qB f z).mpr hit.2
  let path := (simplexPath z w).map (f.realization (by decide)).continuous
  have approaches : MapsTo path.extend (Ioc (0 : ℝ) 1) (connectedComponentIn Ω (f.realization (by decide) w)) := by
    intro r hr
    let t : unitInterval := ⟨r,hr.1.le,hr.2⟩
    rw [path.extend_apply t.property]
    have inRegion : path t ∈ cutDifferenceInTriangle v qA qB f := by
      refine ⟨simplexPath z w t,?_,?_,rfl⟩
      · rw [cutFaceLevel_simplexPath,zeroA,mul_zero,zero_add]
        exact mul_pos hr.1 wa
      · rw [cutFaceLevel_simplexPath,zeroB,mul_zero,zero_add]
        exact mul_neg_of_pos_of_neg hr.1 wb
    exact connected (joinedIn_complement_of_triangleDifference v qA qB hx inRegion)
  have limit : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have result := approaches.closure path.continuous_extend limit
  rwa [path.extend_zero] at result

/-- The geometric crossing belongs to the closure of a component of
the complement of two locally shortest cuts, and that closure is
noncompact. -/
theorem LocallyShortestRegularCut.exists_crossing_in_noncompact_closure
    (minA : LocallyShortestRegularCut v A₁ qA) (minB : LocallyShortestRegularCut v B₁ qB)
    {f : CoverCell v (1 : G) 3} (cross : cutFaceChordsCross v 1 qA qB f) :
    ∃ q : simplex f.base.val, ∃ x ∈ cutDifferenceInTriangle v qA qB f,
      f.realization (by decide) q ∈ cutGeodesicTrace v 1 qA ∩ cutGeodesicTrace v 1 qB ∧
        f.realization (by decide) q ∈ closure (connectedComponentIn Ω x) ∧
        ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  obtain ⟨q,hit⟩ := cutFaceChordsCross.exists_projective_trace_point v 1 qA qB cross
  obtain ⟨x,hx,long⟩ := LocallyShortestRegularCut.exists_complement_component_of_crossing v qA qB minA minB cross
  exact ⟨q,x,hx,hit,mem_closure_complement_component_of_triangleIntersection v qA qB hit hx,long⟩

/-- A component in the selected corner whose closure reaches the
interior of a transverse face has noncompact closure. -/
theorem LocallyShortestRegularCut.no_compact_closure_meeting_transverse_face
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A₁ qA) (minB : LocallyShortestRegularCut v B₁ qB)
    {f : CoverCell v (1 : G) 3} (cross : cutFaceChordsCross v 1 qA qB f)
    {x z : CosetCover v (1 : G)}
    (sideA : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 qA true)
    (sideB : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 qB false)
    (active : ∀ i : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f i))
    (hit : z ∈ closure (connectedComponentIn Ω x)) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  let O : Set (CosetCover v (1 : G)) :=
    ⋂ i : f.base.val, {y | activeVertex v 1 y (liftedCellVertex v 1 f i)}
  have openO : IsOpen O :=
    isOpen_iInter_of_finite (fun i : f.base.val => isOpen_activeVertex v 1 (liftedCellVertex v 1 f i))
  obtain ⟨y,inO,inComponent⟩ := mem_closure_iff.mp hit O openO (mem_iInter.mpr active)
  obtain ⟨q,rfl⟩ := mem_face_of_all_vertices_active v 1 dim (mem_iInter.mp inO)
  have inRegion : f.realization (by decide) q ∈ cutDifferenceInTriangle v qA qB f :=
    ⟨q,(realize_mem_cutGeodesicSide_iff v 1 qA true (.face f) q).mp (sideA inComponent),
      (realize_mem_cutGeodesicSide_iff v 1 qB false (.face f) q).mp (sideB inComponent),rfl⟩
  rw [connectedComponentIn_eq inComponent]
  exact LocallyShortestRegularCut.no_compact_crossing_component_closure v qA qB minA minB cross inRegion

/-- Every component of the complement whose closure meets the interior
of a transverse face has noncompact closure. -/
theorem LocallyShortestRegularCut.no_compact_closure_at_transverse_face
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A₁ qA) (minB : LocallyShortestRegularCut v B₁ qB)
    {f : CoverCell v (1 : G) 3} (cross : cutFaceChordsCross v 1 qA qB f)
    {x z : CosetCover v (1 : G)}
    (active : ∀ i : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f i))
    (hit : z ∈ closure (connectedComponentIn Ω x)) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  have outsideA : connectedComponentIn Ω x ⊆ (cutGeodesicTrace v 1 qA)ᶜ := fun _ h trace =>
    connectedComponentIn_subset Ω x h (Or.inl trace)
  have outsideB : connectedComponentIn Ω x ⊆ (cutGeodesicTrace v 1 qB)ᶜ := fun _ h trace =>
    connectedComponentIn_subset Ω x h (Or.inr trace)
  obtain ⟨sideA,hasA⟩ := exists_cutGeodesicSide_of_preconnected v 1 qA dim
    isPreconnected_connectedComponentIn outsideA
  obtain ⟨sideB,hasB⟩ := exists_cutGeodesicSide_of_preconnected v 1 qB dim
    isPreconnected_connectedComponentIn outsideB
  let revA := fun e => DirectedSide.reversePosition (qA (flipCutEdge v 1 A₁ e))
  let revB := fun e => DirectedSide.reversePosition (qB (flipCutEdge v 1 B₁ e))
  have traceA : cutGeodesicTrace v 1 revA = cutGeodesicTrace v 1 qA := cutGeodesicTrace_complement v 1 qA
  have traceB : cutGeodesicTrace v 1 revB = cutGeodesicTrace v 1 qB := cutGeodesicTrace_complement v 1 qB
  have swapped := cutFaceChordsCross_symm v 1 cross
  cases sideA <;> cases sideB
  · have flipped := cutFaceChordsCross_symm v 1 ((cutFaceChordsCross_complement_right v 1 qB qA f).mpr swapped)
    have onLeft : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 revA true :=
      fun _ h => cutGeodesicSide_subset_reverse v 1 qA dim false (hasA h)
    have result := LocallyShortestRegularCut.no_compact_closure_meeting_transverse_face v revA qB dim
      minA.complement minB flipped (by simpa only [traceA] using onLeft)
      (by simpa only [traceA] using hasB) active (by simpa only [traceA] using hit)
    simpa only [traceA] using result
  · have swap : cutGeodesicTrace v 1 qB ∪ cutGeodesicTrace v 1 qA =
        cutGeodesicTrace v 1 qA ∪ cutGeodesicTrace v 1 qB := union_comm ..
    have result := LocallyShortestRegularCut.no_compact_closure_meeting_transverse_face v qB qA dim
      minB minA swapped (by simpa only [swap] using hasB)
      (by simpa only [swap] using hasA) active (by simpa only [swap] using hit)
    simpa only [swap] using result
  · exact LocallyShortestRegularCut.no_compact_closure_meeting_transverse_face v qA qB dim
      minA minB cross hasA hasB active hit
  · have flipped := (cutFaceChordsCross_complement_right v 1 qA qB f).mpr cross
    have onRight : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 revB false :=
      fun _ h => cutGeodesicSide_subset_reverse v 1 qB dim true (hasB h)
    have result := LocallyShortestRegularCut.no_compact_closure_meeting_transverse_face v qA revB dim
      minA minB.complement flipped (by simpa only [traceB] using hasA) (by simpa only [traceB] using onRight)
      active (by simpa only [traceB] using hit)
    simpa only [traceB] using result

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceChordsCross.exists_projective_trace_point
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.exists_crossing_in_noncompact_closure
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_closure_meeting_transverse_face
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_closure_at_transverse_face
