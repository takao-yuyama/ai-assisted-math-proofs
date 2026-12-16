import WellNestedWordProblem.AnnulusSplitting.DeckSidePullback
import WellNestedWordProblem.AnnulusSplitting.GeometricStripWeight

/-! The strict inclusion of two positioned sides is determined along
the lifted edges. It survives changes that preserve the strict order
of their cut points on every shared edge. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPerturbedSideNesting {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {A B : Set (V × Geometry.Schreier.Vertex a)}
variable {p p' : CutEdge v a A → EdgePosition} {q q' : CutEdge v a B → EdgePosition}

/-- An open positioned side contains an entire trace when it contains
every cut-edge point of the trace. The side is affine on each chart. -/
theorem cutGeodesicTrace_subset_side_of_edgePoints (j : Bool)
    (points : ∀ e, cutEdgePoint p e ∈ cutGeodesicSide v a q j) :
    cutGeodesicTrace v a p ⊆ cutGeodesicSide v a q j := by
  rw [cutGeodesicTrace_eq_projective_trace]
  let N := cutNormalType v a A
  let P := projectivePositions (fun e => cutCoordinate v a e (p e))
  change N.trace P ⊆ _
  rw [NormalType.trace]
  rintro _ (⟨e, rfl⟩ | ⟨g, t, _, rfl⟩)
  · rw [geodesicVertex_eq_liftedEdgePoint v p]
    exact points e
  · obtain ⟨x, y, arc⟩ := N.exists_realizeArc_eq_realization_simplexPath P g
    let c := CutChart.face g.face
    have starts : c.realize x = cutEdgePoint p g.vertex := by
      have atZero := arc 0
      rw [Path.source, Path.source, geodesicVertex_eq_liftedEdgePoint v p] at atZero
      exact atZero
    have ends : c.realize y = cutEdgePoint p (N.other g).vertex := by
      have atOne := arc 1
      rw [Path.target, Path.target, geodesicVertex_eq_liftedEdgePoint v p] at atOne
      exact atOne
    have left := (realize_mem_cutGeodesicSide_iff v a q j c x).mp (starts.symm ▸ points g.vertex)
    have right := (realize_mem_cutGeodesicSide_iff v a q j c y).mp (ends.symm ▸ points (N.other g).vertex)
    rw [← arc t]
    apply (realize_mem_cutGeodesicSide_iff v a q j c (simplexPath x y t)).mpr
    change onCutSide j (cutFaceLevel v a q g.face (simplexPath x y t))
    rw [cutFaceLevel_simplexPath]
    exact onCutSide_interpolate j left right t

/-- To nest a closed side inside an open side it suffices to check
vertex colours and the marked edge points of both positioned cuts. -/
theorem closure_cutGeodesicSide_subset_of_edgePoints
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i j : Bool)
    (vertices : cutVertexSide a A i ⊆ cutVertexSide a B j)
    (forward : ∀ e, cutEdgePoint p e ∈ cutGeodesicSide v a q j)
    (backward : ∀ d, cutEdgePoint q d ∈ cutGeodesicSide v a p (!i)) :
    closure (cutGeodesicSide v a p i) ⊆ cutGeodesicSide v a q j := by
  have first := cutGeodesicTrace_subset_side_of_edgePoints j forward
  have second := cutGeodesicTrace_subset_side_of_edgePoints (!i) backward
  have apart (k : Bool) (r : CutEdge v a A → EdgePosition) :
      Disjoint (cutGeodesicSide v a r k) (cutGeodesicSide v a r (!k)) := by
    cases k
    · exact (disjoint_cutGeodesicSides v a r).symm
    · exact disjoint_cutGeodesicSides v a r
  have sides : cutGeodesicSide v a p i ⊆ cutGeodesicSide v a q j := by
    intro z hz
    obtain ⟨x, hx, path, inside⟩ := exists_joinedIn_cutGeodesicSide_vertex v a p i hz
    have outside : range path ⊆ (cutGeodesicTrace v a q)ᶜ := by
      rintro _ ⟨t, rfl⟩ hit
      exact Set.disjoint_left.mp (apart i p) (inside t) (second hit)
    obtain ⟨k, certain⟩ := exists_cutGeodesicSide_of_preconnected v a q dim
      (isPreconnected_range path.continuous) outside
    have endpoint := (vertex_mem_cutGeodesicSide_iff v a q j x).mpr (vertices hx)
    have endIn := certain ⟨1, path.target⟩
    have same : k = j := by
      cases k <;> cases j
      · rfl
      · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v a q) endpoint endIn).elim
      · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v a q) endIn endpoint).elim
      · rfl
    exact same ▸ certain ⟨0, path.source⟩
  rw [closure_cutGeodesicSide_eq_compl_opposite p dim i,
    compl_cutGeodesicSide_eq_trace_union p dim (!i), Bool.not_not]
  exact union_subset first sides

private theorem strict_order_of_sideParameter {x y : EdgePosition} :
    sideParameter x.val < sideParameter y.val ↔ x < y := by
  refine ⟨fun lt => lt_of_not_ge fun bad => ?_, fun lt => sideParameter_strictMonoOn x.property y.property lt⟩
  exact lt.not_ge (sideParameter_strictMonoOn.monotoneOn y.property x.property bad)

omit [Fintype V] in
/-- Recover the two strict comparisons in the direction of one cut edge
from the corresponding comparisons in the fixed orientation. -/
private theorem preserves_order_in_cut_direction (e : CutEdge v a A) {x y x' y' : EdgePosition}
    (order :
      (cutCoordinate v a e x < cutCoordinate v a e y → cutCoordinate v a e x' < cutCoordinate v a e y') ∧
      (cutCoordinate v a e y < cutCoordinate v a e x → cutCoordinate v a e y' < cutCoordinate v a e x')) :
    (x < y → x' < y') ∧ (y < x → y' < x') := by
  unfold cutCoordinate at order
  split_ifs at order
  · exact order
  · simp only [DirectedSide.reversePosition_lt_reversePosition_iff] at order
    exact order.symm

/-- The side of a marked point relative to a second cut is preserved
when strict comparisons of the two markers on their shared edges are
preserved. An edge crossed by just one cut needs no comparison. -/
theorem cutEdgePoint_mem_side_of_preserved_cutOrder
    (order : ∀ (e : CutEdge v a A) (d : CutEdge v a B),
      cutEdgeCell v a A e = cutEdgeCell v a B d →
      (cutCoordinate v a e (p e) < cutCoordinate v a d (q d) →
        cutCoordinate v a e (p' e) < cutCoordinate v a d (q' d)) ∧
      (cutCoordinate v a d (q d) < cutCoordinate v a e (p e) →
        cutCoordinate v a d (q' d) < cutCoordinate v a e (p' e)))
    (j : Bool) (e : CutEdge v a A) (member : cutEdgePoint p e ∈ cutGeodesicSide v a q j) :
    cutEdgePoint p' e ∈ cutGeodesicSide v a q' j := by
  classical
  let c := CutChart.edge e.property.1
  let parameter (t : EdgePosition) : c.Param :=
    ⟨sideParameter t.val, (sideParameter_mem t.property).1.le, (sideParameter_mem t.property).2.le⟩
  change c.realize (parameter (p e)) ∈ _ at member
  change c.realize (parameter (p' e)) ∈ _
  rw [realize_mem_cutGeodesicSide_iff] at member ⊢
  change onCutSide j (cutGraphEdgeLevel v a q e.property.1 (parameter (p e))) at member
  change onCutSide j (cutGraphEdgeLevel v a q' e.property.1 (parameter (p' e)))
  by_cases first : e.val.1 ∈ B <;> by_cases last : e.val.2 ∈ B
  · simpa only [cutGraphEdgeLevel, dite_eq_left first, dite_eq_left last] using member
  · let d : CutEdge v a B := ⟨e.val, e.property.1, first, last⟩
    have same := cutEdgeCell_congr v a e d rfl
    have canonical (t : EdgePosition) : cutCoordinate v a d t = cutCoordinate v a e t := rfl
    have preserves : (p e < q d → p' e < q' d) ∧ (q d < p e → q' d < p' e) := by
      apply preserves_order_in_cut_direction e
      simpa only [canonical] using order e d same
    cases j
    · simp only [onCutSide, cutGraphEdgeLevel, dite_eq_left first, dite_eq_right last,
        parameter, sub_neg, strict_order_of_sideParameter] at member ⊢
      exact preserves.2 member
    · simp only [onCutSide, cutGraphEdgeLevel, dite_eq_left first, dite_eq_right last,
        parameter, sub_pos, strict_order_of_sideParameter] at member ⊢
      exact preserves.1 member
  · let d : CutEdge v a B := ⟨(e.val.2, e.val.1), e.property.1.symm, last, first⟩
    let f := (flipCutEdge v a A).symm e
    have sameFlip : cutEdgeCell v a Aᶜ f = cutEdgeCell v a B d := cutEdgeCell_congr v a f d rfl
    have sameE : cutEdgeCell v a Aᶜ f = cutEdgeCell v a A e := by
      simpa only [Equiv.apply_symm_apply, f] using cutEdgeCell_complement v a f
    have same := sameE.symm.trans sameFlip
    have canonical (t : EdgePosition) :
        cutCoordinate v a d t = cutCoordinate v a e (DirectedSide.reversePosition t) := by
      have aligned : cutCoordinate v a d t = cutCoordinate v a f t := rfl
      have flip := cutCoordinate_complement v a f (DirectedSide.reversePosition t)
      rw [DirectedSide.reversePosition_reversePosition, Equiv.apply_symm_apply] at flip
      exact aligned.trans flip
    have preserves :
        (p e < DirectedSide.reversePosition (q d) → p' e < DirectedSide.reversePosition (q' d)) ∧
        (DirectedSide.reversePosition (q d) < p e → DirectedSide.reversePosition (q' d) < p' e) := by
      apply preserves_order_in_cut_direction e
      simpa only [canonical] using order e d same
    have level (b : CutEdge v a B → EdgePosition) (t : EdgePosition) :
        cutGraphEdgeLevel v a b e.property.1 (parameter t) =
          sideParameter t.val - sideParameter (DirectedSide.reversePosition (b d)).val := by
      simp only [cutGraphEdgeLevel, dite_eq_right first, dite_eq_left last, parameter]
      change sideParameter (b d).val - (1 - sideParameter t.val) =
        sideParameter t.val - sideParameter (1 - (b d).val)
      rw [sideParameter_mirror]
      ring
    rw [level] at member ⊢
    cases j
    · simp only [onCutSide, sub_neg, strict_order_of_sideParameter] at member ⊢
      exact preserves.1 member
    · simp only [onCutSide, sub_pos, strict_order_of_sideParameter] at member ⊢
      exact preserves.2 member
  · simpa only [cutGraphEdgeLevel, dite_eq_right first, dite_eq_right last] using member

/-- Repositioning both cuts while preserving every strict shared-edge
order preserves the inclusion of a closed side in an open side. -/
theorem closure_cutGeodesicSide_subset_of_preserved_cutOrder
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i j : Bool)
    (order : ∀ (e : CutEdge v a A) (d : CutEdge v a B),
      cutEdgeCell v a A e = cutEdgeCell v a B d →
      (cutCoordinate v a e (p e) < cutCoordinate v a d (q d) →
        cutCoordinate v a e (p' e) < cutCoordinate v a d (q' d)) ∧
      (cutCoordinate v a d (q d) < cutCoordinate v a e (p e) →
        cutCoordinate v a d (q' d) < cutCoordinate v a e (p' e)))
    (nested : closure (cutGeodesicSide v a p i) ⊆ cutGeodesicSide v a q j) :
    closure (cutGeodesicSide v a p' i) ⊆ cutGeodesicSide v a q' j := by
  have dual : closure (cutGeodesicSide v a q (!j)) ⊆ cutGeodesicSide v a p (!i) := by
    rw [closure_cutGeodesicSide_eq_compl_opposite p dim i] at nested
    rw [closure_cutGeodesicSide_eq_compl_opposite q dim (!j), Bool.not_not]
    simpa only [compl_compl] using compl_subset_compl.mpr nested
  refine closure_cutGeodesicSide_subset_of_edgePoints dim i j (fun x hx => ?_) (fun e => ?_) (fun d => ?_)
  · exact (vertex_mem_cutGeodesicSide_iff v a q j x).mp
      (nested (subset_closure ((vertex_mem_cutGeodesicSide_iff v a p i x).mpr hx)))
  · apply cutEdgePoint_mem_side_of_preserved_cutOrder order
    apply nested
    rw [closure_cutGeodesicSide_eq_compl_opposite p dim i]
    exact fun opposite => cutGeodesicSide_subset_compl v a p (!i) opposite (cutEdgePoint_mem_trace p e)
  · apply cutEdgePoint_mem_side_of_preserved_cutOrder (fun d e eq => (order e d eq.symm).symm)
    apply dual
    rw [closure_cutGeodesicSide_eq_compl_opposite q dim (!j), Bool.not_not]
    exact fun opposite => cutGeodesicSide_subset_compl v a q j opposite (cutEdgePoint_mem_trace q d)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.closure_cutGeodesicSide_subset_of_preserved_cutOrder
