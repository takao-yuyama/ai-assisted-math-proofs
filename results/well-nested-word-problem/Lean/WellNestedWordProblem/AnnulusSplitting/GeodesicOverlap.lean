import WellNestedWordProblem.AnnulusSplitting.PeriodicOverlap
import WellNestedWordProblem.AnnulusSplitting.PositionedCutFace
import WellNestedWordProblem.AnnulusSplitting.FinitePatchFaces
import WNGraphFiniteCornerUncrossing
import Mathlib.Order.Interval.Set.Infinite

/-! The common frontier of two cuts bounds the support of the
intersection of their positioned geodesic traces. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicOverlap {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)

local notation "D" => liftedGraph v a
local notation "T" => cutNormalType v a A
local notation "P" => projectivePositions (fun e => cutCoordinate v a e (pA e))

theorem realizedVertex_active {e : CutEdge v a A} {y : V × Geometry.Schreier.Vertex a}
    (mem : (cutEdgeCell v a A e).HasVertex y) :
    activeVertex v a ((T).realizeVertex P e) y := by
  let i : (cutEdgeCell v a A e).base.val := ⟨y.1,mem.member⟩
  let t : unitInterval := ⟨(P e).val,(P e).property.1.le,(P e).property.2.le⟩
  have sheet := (cutEdgeCell v a A e).sheetAt_realization (by decide)
    (edgeParameter (cutEdgeCell v a A e).base t) i
  exact ⟨((T).realizeVertex_support P e y.1).mpr mem.member,sheet.trans mem.sheet⟩

theorem realizedArc_active (g : CutGerm v a A) {t : unitInterval}
    (inside : (t : ℝ) ∈ Ioo (0 : ℝ) 1) {y : V × Geometry.Schreier.Vertex a} (mem : g.face.HasVertex y) :
    activeVertex v a ((T).realizeArc P g t) y :=
  ⟨((T).realizeArc_support P g t inside y.1).mpr mem.member,
    (((T).realizeArc_sheetAt P g t ⟨y.1,mem.member⟩).trans mem.sheet)⟩

/-- A point on the geodesic trace has an active crossed edge. -/
theorem exists_activeEdge_of_mem_cutGeodesicTrace {x : CosetCover v a}
    (hit : x ∈ cutGeodesicTrace v a pA) : ∃ e : CutEdge v a A, activeEdge v a A x e := by
  rw [cutGeodesicTrace_eq_projective_trace] at hit
  rcases hit with ⟨e,rfl⟩ | ⟨g,t,inside,rfl⟩
  · obtain ⟨first,last⟩ := cutEdgeEnds v a A e
    exact ⟨e,realizedVertex_active v a pA first,realizedVertex_active v a pA last⟩
  · obtain ⟨first,last⟩ := cutEdgeEnds v a A g.vertex
    exact ⟨g.vertex,realizedArc_active v a pA g inside (g.property.hasVertex first),
      realizedArc_active v a pA g inside (g.property.hasVertex last)⟩

/-- All active vertices at a point on a cut trace belong to the
frontier, including the vertex opposite a crossed side of a face. -/
theorem activeVertex_mem_frontier_of_mem_cutGeodesicTrace {x : CosetCover v a} {y : V × Geometry.Schreier.Vertex a}
    (hit : x ∈ cutGeodesicTrace v a pA) (active : activeVertex v a x y) :
    y ∈ frontier D A := by
  obtain ⟨e,left,right⟩ := exists_activeEdge_of_mem_cutGeodesicTrace v a pA hit
  by_cases inA : y ∈ A
  · have separate : y.1 ≠ e.val.2.1 := fun eq =>
      e.property.2.2 ((activeVertex_injective v a active right eq) ▸ inA)
    exact ⟨e.val.2,activeVertex_adj v a active right separate,fun h => e.property.2.2 (h.mp inA)⟩
  · have separate : y.1 ≠ e.val.1.1 := fun eq =>
      inA ((activeVertex_injective v a active left eq).symm ▸ e.property.2.1)
    exact ⟨e.val.1,activeVertex_adj v a active left separate,fun h => inA (h.mpr e.property.2.1)⟩

/-- The frontier consists of the active vertices of points on the trace. -/
theorem mem_frontier_iff_active_on_cutGeodesicTrace (y : V × Geometry.Schreier.Vertex a) :
    y ∈ frontier D A ↔ ∃ x ∈ cutGeodesicTrace v a pA, activeVertex v a x y := by
  constructor
  · rintro ⟨z,edge,different⟩
    by_cases inside : y ∈ A
    · let e : CutEdge v a A := ⟨(y,z),edge,inside,fun h => different (iff_of_true inside h)⟩
      refine ⟨(T).realizeVertex P e,?_,realizedVertex_active v a pA (cutEdgeEnds v a A e).1⟩
      rw [cutGeodesicTrace_eq_projective_trace]
      exact Or.inl ⟨e,rfl⟩
    · have other : z ∈ A := by
        by_contra outside
        exact different (iff_of_false inside outside)
      let e : CutEdge v a A := ⟨(z,y),edge.symm,other,inside⟩
      refine ⟨(T).realizeVertex P e,?_,realizedVertex_active v a pA (cutEdgeEnds v a A e).2⟩
      rw [cutGeodesicTrace_eq_projective_trace]
      exact Or.inl ⟨e,rfl⟩
  · rintro ⟨x,hit,active⟩
    exact activeVertex_mem_frontier_of_mem_cutGeodesicTrace v a pA hit active

/-- Only finitely many closed triangles meet both traces at a common point
if the cuts have finite common frontier. -/
theorem finite_faces_meeting_cutGeodesicTrace_inter
    (finite : (frontier D A ∩ frontier D B).Finite) :
    {f : CoverCell v a 3 | ∃ q : simplex f.base.val,
      f.realization (by decide) q ∈ cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB}.Finite := by
  apply (touchingFaces_finite v a finite).subset
  rintro f ⟨q,hit⟩
  let x := f.realization (by decide) q
  obtain ⟨i,hi⟩ := exists_positive K x.1
  have active := activeVertex_at v a hi
  have mem : i ∈ f.base.val := mem_face_of_openStar active.1 q.property
  refine ⟨vertexAt v a x i,⟨activeVertex_mem_frontier_of_mem_cutGeodesicTrace v a pA hit.1 active,
    activeVertex_mem_frontier_of_mem_cutGeodesicTrace v a pB hit.2 active⟩,?_⟩
  exact ⟨mem,(f.sheetAt_realization (by decide) q ⟨i,mem⟩).symm⟩

/-- The intersection restricted to a closed triangle is the image of
the two simultaneous zero levels on its compact simplex. -/
theorem isCompact_cutGeodesicTrace_inter_face (f : CoverCell v a 3) :
    IsCompact ((cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) ∩ range (f.realization (by decide))) := by
  let zeros : Set (simplex f.base.val) := {q | cutFaceLevel v a pA f q = 0 ∧ cutFaceLevel v a pB f q = 0}
  have eq : (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) ∩ range (f.realization (by decide)) =
      (f.realization (by decide)) '' zeros := by
    ext x
    constructor
    · rintro ⟨⟨sideA,sideB⟩,⟨q,rfl⟩⟩
      exact ⟨q,⟨(cutFaceLevel_eq_zero_iff v a pA f q).mpr sideA,
        (cutFaceLevel_eq_zero_iff v a pB f q).mpr sideB⟩,rfl⟩
    · rintro ⟨q,⟨zeroA,zeroB⟩,rfl⟩
      exact ⟨⟨(cutFaceLevel_eq_zero_iff v a pA f q).mp zeroA,
        (cutFaceLevel_eq_zero_iff v a pB f q).mp zeroB⟩,q,rfl⟩
  let _ : CompactSpace (simplex f.base.val) := isCompact_iff_compactSpace.mp (simplex_compact _)
  have closed : IsClosed zeros :=
    (isClosed_eq (continuous_cutFaceLevel v a pA f) continuous_const).inter
      (isClosed_eq (continuous_cutFaceLevel v a pB f) continuous_const)
  rw [eq]
  exact closed.isCompact.image (f.realization (by decide)).continuous

/-- In a closed face the traces share at most a point, or the full
closed arc of the first trace. Two distinct common points force the
affine level of the second trace to vanish along that whole arc. -/
theorem cutGeodesicTrace_inter_face_subsingleton_or_arc (f : CoverCell v a 3) :
    let overlap := (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) ∩ range (f.realization (by decide))
    overlap.Subsingleton ∨ ∃ g : (T).faceGerms f, overlap = range ((T).realizeArc P g.val) := by
  classical
  set overlap := (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) ∩ range (f.realization (by decide))
  change overlap.Subsingleton ∨ _
  by_cases two : ∃ x ∈ overlap, ∃ y ∈ overlap, x ≠ y
  · obtain ⟨x,⟨⟨xA,xB⟩,⟨qx,eqx⟩⟩,y,⟨⟨yA,yB⟩,⟨qy,eqy⟩⟩,different⟩ := two
    have someGerm : ∃ g : (T).faceGerms f, f.realization (by decide) qx ∈ range ((T).realizeArc P g.val) := by
      rw [← (T).mem_trace_iff_faceGerm_hit P,← cutGeodesicTrace_eq_projective_trace,eqx]
      exact xA
    obtain ⟨g,⟨t,tx⟩⟩ := someGerm
    let arc := (T).realizeArc P g.val
    have onArc (w : simplex f.base.val) :
        f.realization (by decide) w ∈ cutGeodesicTrace v a pA ↔ f.realization (by decide) w ∈ range arc :=
      (cutFaceLevel_eq_zero_iff v a pA f w).symm.trans (cutFaceLevel_eq_zero_iff_mem_germ v a pA g w)
    obtain ⟨s,sy⟩ := (onArc qy).mp (eqy ▸ yA)
    have distinct : (t : ℝ) ≠ (s : ℝ) := fun eq =>
      different ((tx.trans eqx).symm.trans ((congrArg arc (Subtype.ext eq)).trans (sy.trans eqy)))
    obtain ⟨u,w,chart⟩ : ∃ u w : simplex f.base.val, ∀ r : unitInterval,
        f.realization (by decide) (simplexPath u w r) = arc r := by
      obtain ⟨g,same⟩ := g
      subst f
      exact (T).exists_realizeArc_eq_realization_simplexPath P g
    let L := cutFaceLevel v a pB f u
    let R := cutFaceLevel v a pB f w
    have equation (r : unitInterval) :
        arc r ∈ cutGeodesicTrace v a pB ↔ (1 - (r : ℝ)) * L + (r : ℝ) * R = 0 := by
      rw [← chart,← cutFaceLevel_eq_zero_iff,cutFaceLevel_simplexPath]
    have atT := (equation t).mp ((tx.trans eqx) ▸ xB)
    have atS := (equation s).mp ((sy.trans eqy) ▸ yB)
    have zeroProduct : ((t : ℝ) - (s : ℝ)) * (R - L) = 0 := by
      linear_combination atT - atS
    have same : R = L := sub_eq_zero.mp ((mul_eq_zero.mp zeroProduct).resolve_left (sub_ne_zero.mpr distinct))
    have zero : L = 0 := by
      rw [same] at atT
      linear_combination atT
    refine Or.inr ⟨g,Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨⟨first,_⟩,⟨q,rfl⟩⟩
      exact (onArc q).mp first
    · rintro _ ⟨r,rfl⟩
      refine ⟨⟨?_,(equation r).mpr (by rw [same,zero]; ring)⟩,simplexPath u w r,chart r⟩
      rw [← chart r]
      exact (onArc _).mpr ⟨r,(chart r).symm⟩
  · refine Or.inl (fun x hx y hy => ?_)
    by_contra different
    exact two ⟨x,hx,y,hy,different⟩

/-- Cover the intersection by finitely many edge points and the portions
of the finitely many closed triangles where both traces meet. -/
theorem exists_finite_cutGeodesicTrace_inter_cover
    (finite : (frontier D A ∩ frontier D B).Finite) :
    ∃ (points : Set (CosetCover v a)) (faces : Set (CoverCell v a 3)), points.Finite ∧ faces.Finite ∧
      (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) = points ∪
        ⋃ f ∈ faces, (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) ∩ range (f.realization (by decide)) := by
  let _ := graphLocallyFinite v a
  let overlap := cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB
  let edgePoints : Set (CutEdge v a A) := {e | (T).realizeVertex P e ∈ overlap}
  have finiteEdges : edgePoints.Finite := by
    apply (touchingEdges_finite D finite).of_injOn
      (f := fun e : CutEdge v a A => e.val) _ Subtype.val_injective.injOn
    intro e (hit : (T).realizeVertex P e ∈ overlap)
    have active := realizedVertex_active v a pA (cutEdgeEnds v a A e).1
    exact ⟨e.property.1,Or.inl ⟨activeVertex_mem_frontier_of_mem_cutGeodesicTrace v a pA hit.1 active,
      activeVertex_mem_frontier_of_mem_cutGeodesicTrace v a pB hit.2 active⟩⟩
  let faces : Set (CoverCell v a 3) := {f | ∃ q : simplex f.base.val, f.realization (by decide) q ∈ overlap}
  have finiteFaces : faces.Finite := finite_faces_meeting_cutGeodesicTrace_inter v a pA pB finite
  have cover : overlap =
      (T).realizeVertex P '' edgePoints ∪
        ⋃ f ∈ faces, overlap ∩ range (f.realization (by decide)) := by
    ext x
    constructor
    · intro hit
      have onA := hit.1
      rw [cutGeodesicTrace_eq_projective_trace] at onA
      rcases onA with ⟨e,rfl⟩ | ⟨g,t,inside,rfl⟩
      · exact Or.inl ⟨e,hit,rfl⟩
      · obtain ⟨q,hq⟩ := (T).realizeArc_mem_realization P g rfl t
        exact Or.inr (mem_iUnion₂.mpr ⟨g.face,⟨q,hq ▸ hit⟩,hit,⟨q,hq⟩⟩)
    · rintro (⟨e,he,rfl⟩ | onFace)
      · exact he
      · obtain ⟨_,_,hit,_⟩ := mem_iUnion₂.mp onFace
        exact hit
  exact ⟨_,faces,finiteEdges.image _,finiteFaces,cover⟩

/-- The intersection consists of finitely many points and full arcs in
finitely many lifted triangles. -/
theorem exists_finite_cutGeodesicTrace_inter_arcs
    (finite : (frontier D A ∩ frontier D B).Finite) :
    ∃ (points : Set (CosetCover v a)) (faces : Set (CoverCell v a 3)) (g : ∀ f : faces, (T).faceGerms f.val),
      points.Finite ∧ faces.Finite ∧ (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) = points ∪
        ⋃ f : faces, range ((T).realizeArc P (g f).val) := by
  classical
  obtain ⟨edgePoints,faces,finitePoints,finiteFaces,cover⟩ :=
    exists_finite_cutGeodesicTrace_inter_cover v a pA pB finite
  let overlap := cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB
  let portion (f : CoverCell v a 3) := overlap ∩ range (f.realization (by decide))
  have split : overlap = edgePoints ∪ ⋃ f ∈ faces, portion f := cover
  let shares (f : CoverCell v a 3) := ∃ g : (T).faceGerms f, portion f = range ((T).realizeArc P g.val)
  let arcFaces : Set (CoverCell v a 3) := {f ∈ faces | shares f}
  let pointFaces : Set (CoverCell v a 3) := {f ∈ faces | ¬ shares f}
  let arc (f : arcFaces) : (T).faceGerms f.val := Classical.choose f.property.2
  have arcEq (f : arcFaces) : portion f.val = range ((T).realizeArc P (arc f).val) :=
    Classical.choose_spec f.property.2
  have finiteExtra : (⋃ f ∈ pointFaces, portion f).Finite := by
    have finitePointFaces : pointFaces.Finite := finiteFaces.subset (fun _ hf => hf.1)
    refine finitePointFaces.biUnion (fun f hf => ?_)
    rcases cutGeodesicTrace_inter_face_subsingleton_or_arc v a pA pB f with one | full
    · exact one.finite
    · exact (hf.2 full).elim
  refine ⟨_,arcFaces,arc,finitePoints.union finiteExtra,finiteFaces.subset (fun _ hf => hf.1),?_⟩
  change overlap = (edgePoints ∪ ⋃ f ∈ pointFaces, portion f) ∪ ⋃ f : arcFaces, range ((T).realizeArc P (arc f).val)
  ext x
  constructor
  · intro hx
    rw [split] at hx
    rcases hx with edge | rest
    · exact Or.inl (Or.inl edge)
    · obtain ⟨f,hf,hx⟩ := mem_iUnion₂.mp rest
      by_cases shared : shares f
      · let i : arcFaces := ⟨f,hf,shared⟩
        exact Or.inr (mem_iUnion.mpr ⟨i,by rw [← arcEq i]; exact hx⟩)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨f,⟨hf,shared⟩,hx⟩))
  · rintro ((edge | point) | onArc)
    · rw [split]
      exact Or.inl edge
    · obtain ⟨_,_,hx⟩ := mem_iUnion₂.mp point
      exact hx.1
    · obtain ⟨f,hx⟩ := mem_iUnion.mp onArc
      rw [← arcEq f] at hx
      exact hx.1

/-- A finite common frontier gives a compact intersection of the two
geodesic traces. No assumption on transversality is needed. -/
theorem isCompact_cutGeodesicTrace_inter_of_finite_frontier
    (finite : (frontier D A ∩ frontier D B).Finite) :
    IsCompact (cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB) := by
  obtain ⟨points,faces,finitePoints,finiteFaces,cover⟩ :=
    exists_finite_cutGeodesicTrace_inter_cover v a pA pB finite
  rw [cover]
  exact finitePoints.isCompact.union (finiteFaces.isCompact_biUnion
    fun f _ => isCompact_cutGeodesicTrace_inter_face v a pA pB f)

/-- With finite common frontier, infinitely many intersection points
occur precisely when the traces share an entire arc. -/
theorem finite_cutGeodesicTrace_inter_iff_no_common_arc
    (finite : (frontier D A ∩ frontier D B).Finite) :
    let overlap := cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB
    overlap.Finite ↔ ∀ g : CutGerm v a A, ¬ range ((T).realizeArc P g) ⊆ overlap := by
  let overlap := cutGeodesicTrace v a pA ∩ cutGeodesicTrace v a pB
  change overlap.Finite ↔ _
  constructor
  · intro h g common
    let _ : Infinite unitInterval := Icc.infinite (by norm_num : (0 : ℝ) < 1)
    exact (infinite_range_of_injective ((T).realizeArc_injective P g)) (h.subset common)
  · intro noCommon
    obtain ⟨points,faces,finitePoints,finiteFaces,cover⟩ :=
      exists_finite_cutGeodesicTrace_inter_cover v a pA pB finite
    rw [show overlap = _ from cover]
    exact finitePoints.union (finiteFaces.biUnion fun f _ => by
      rcases cutGeodesicTrace_inter_face_subsingleton_or_arc v a pA pB f with one | ⟨g,eq⟩
      · exact one.finite
      · exact (noCommon g.val (eq ▸ inter_subset_left)).elim)

variable (b : G) {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}

/-- Lifted cuts with no common nonidentity period have compactly
intersecting geodesic traces, for any choice of arc positions. -/
theorem isCompact_regularCutGeodesicTraces_inter
    (trivial : ∀ m n : ℤ, a ^ m = b ^ n → a ^ m = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition) :
    IsCompact (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q) :=
  isCompact_cutGeodesicTrace_inter_of_finite_frontier v 1 p q
    (finite_frontier_inter_regularCutSides v a b trivial left right)

/-- For distinct cyclic periods with trivial intersection, the common
part of the two lifted geodesic traces is a finite union of arcs and points. -/
theorem exists_finite_regularCutGeodesicTraces_inter_arcs
    (trivial : ∀ m n : ℤ, a ^ m = b ^ n → a ^ m = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition) :
    let N := cutNormalType v 1 (regularCutSide v a S)
    let Q := projectivePositions (fun e => cutCoordinate v 1 e (p e))
    ∃ (points : Set (CosetCover v (1 : G))) (faces : Set (CoverCell v (1 : G) 3))
      (g : ∀ f : faces, N.faceGerms f.val), points.Finite ∧ faces.Finite ∧
      cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q = points ∪ ⋃ f : faces, range (N.realizeArc Q (g f).val) :=
  exists_finite_cutGeodesicTrace_inter_arcs v 1 p q (finite_frontier_inter_regularCutSides v a b trivial left right)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.activeVertex_mem_frontier_of_mem_cutGeodesicTrace
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.isCompact_regularCutGeodesicTraces_inter
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_finite_regularCutGeodesicTraces_inter_arcs
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.finite_cutGeodesicTrace_inter_iff_no_common_arc
