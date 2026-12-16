import WellNestedWordProblem.AnnulusSplitting.CutTrackIntersection
import WellNestedWordProblem.AnnulusSplitting.LocalCutMinimum

/-! Local cut minimality is independent of the choice of inside. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLocalCutOrientation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

/-- Changing the inside of a cut preserves the length in any triangle. -/
theorem cutFaceLength_complement (p : CutEdge v a S → EdgePosition) (f : CoverCell v a 3) :
    cutFaceLength v a Sᶜ (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) f =
      cutFaceLength v a S p f := by
  by_cases hit : ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence f
  · obtain ⟨e,inc⟩ := hit
    let s := cutNormalType v a S
    let g : CutGerm v a S := ⟨(e,f),inc⟩
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v a S).mp inc
    have inc' : (cutEdgeCell v a S (s.other g).vertex).Incidence f := by
      change (cutEdgeCell v a S (s.other g).vertex).Incidence g.face
      rw [← s.other_face g]
      exact s.other_incidence g
    obtain ⟨k,l,hk,hl⟩ := (cutEdgeCell_incident_iff v a S).mp inc'
    have e_first : liftedCellVertex v a f i ∈ S := hi.symm ▸ e.property.2.1
    have e_last : liftedCellVertex v a f j ∉ S := hj.symm ▸ e.property.2.2
    have d_first : liftedCellVertex v a f k ∈ S := hk.symm ▸ (s.other g).vertex.property.2.1
    have d_last : liftedCellVertex v a f l ∉ S := hl.symm ▸ (s.other g).vertex.property.2.2
    have different : (i,j) ≠ (k,l) := by
      intro same
      have left : i = k := congrArg Prod.fst same
      have right : j = l := congrArg Prod.snd same
      apply s.other_edge g
      apply congrArg s.edge
      apply Subtype.ext
      exact Prod.ext (hk.symm.trans ((congrArg (liftedCellVertex v a f) left.symm).trans hi))
        (hl.symm.trans ((congrArg (liftedCellVertex v a f) right.symm).trans hj))
    have opposite : (j,i) ≠ (l,k) := fun eq => different (congrArg Prod.swap eq)
    have j_in : liftedCellVertex v a f j ∈ Sᶜ := e_last
    have i_out : liftedCellVertex v a f i ∉ Sᶜ := fun h => h e_first
    have l_in : liftedCellVertex v a f l ∈ Sᶜ := d_last
    have k_out : liftedCellVertex v a f k ∉ Sᶜ := fun h => h d_first
    have old := cutFaceLength_eq_dist v a S p e_first e_last d_first d_last different
    have flipped := cutFaceLength_eq_dist v a Sᶜ
      (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) j_in i_out l_in k_out opposite
    have left : flipCutEdge v a S (faceCrossingEdge v a Sᶜ j_in i_out) =
        faceCrossingEdge v a S e_first e_last := Subtype.ext rfl
    have right : flipCutEdge v a S (faceCrossingEdge v a Sᶜ l_in k_out) =
        faceCrossingEdge v a S d_first d_last := Subtype.ext rfl
    dsimp only at old flipped
    rw [left,right,DirectedSide.between_point_reversePosition,DirectedSide.between_point_reversePosition] at flipped
    exact flipped.symm.trans old
  · have noComplement : ¬ ∃ e : CutEdge v a Sᶜ, (cutEdgeCell v a Sᶜ e).Incidence f := by
      rintro ⟨e,inc⟩
      exact hit ⟨flipCutEdge v a S e,cutEdgeCell_complement v a e ▸ inc⟩
    simp [cutFaceLength,hit,noComplement]

variable [Fintype V]

/-- Changing the inside of a cut also preserves its geodesic trace. -/
theorem cutGeodesicTrace_complement (p : CutEdge v a S → EdgePosition) :
    cutGeodesicTrace v a (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) =
      cutGeodesicTrace v a p := by
  rw [cutGeodesicTrace_eq_projective_trace,cutGeodesicTrace_eq_projective_trace,
    cutNormalType_complement_eq_reindex v a]
  have positions :
      projectivePositions (fun e => cutCoordinate v a e (DirectedSide.reversePosition (p (flipCutEdge v a S e)))) =
        projectivePositions (fun e => cutCoordinate v a e (p e)) ∘ flipCutEdge v a S := by
    funext e
    simp only [Function.comp_apply,projectivePositions,cutCoordinate_complement]
  rw [positions,NormalType.trace_reindex]

/-- Reflecting the directed positions preserves the local length. -/
theorem localCutLength_complement {F : Set (V × Geometry.Schreier.Vertex a)} (finite : F.Finite)
    (p : CutEdge v a S → EdgePosition) :
    localCutLength v a finite (fun e => DirectedSide.reversePosition (p (flipCutEdge v a S e))) =
      localCutLength v a finite p := by
  unfold localCutLength
  exact Finset.sum_congr rfl (fun f _ => cutFaceLength_complement v a p f)

private theorem localCutWeight_complement {X : Type} (D : SimpleGraph X) (F S : Set X) :
    localCutWeight D F Sᶜ = localCutWeight D F S := by
  let E := complementCrossingEquiv D S
  have same (e : crossingEdges D Sᶜ) : e.val ∈ touchingEdges D F ↔ (E e).val ∈ touchingEdges D F := by
    change e.val ∈ touchingEdges D F ↔ e.val.swap ∈ touchingEdges D F
    simp only [touchingEdges,mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap,D.adj_comm,or_comm]
  apply Nat.card_congr
  exact
    { toFun := fun e => ⟨(E ⟨e.val,e.property.1⟩).val,
        (E ⟨e.val,e.property.1⟩).property,(same ⟨e.val,e.property.1⟩).mp e.property.2⟩
      invFun := fun e => ⟨(E.symm ⟨e.val,e.property.1⟩).val,
        (E.symm ⟨e.val,e.property.1⟩).property,
        (same (E.symm ⟨e.val,e.property.1⟩)).mpr (by rw [Equiv.apply_symm_apply]; exact e.property.2)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- A locally shortest cut stays locally shortest when its two sides
are exchanged and its coordinates are reflected. -/
theorem LocallyShortestRegularCut.complement {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    {p : CutEdge v 1 U → EdgePosition} (minimum : LocallyShortestRegularCut v U p) :
    LocallyShortestRegularCut v Uᶜ (fun e => DirectedSide.reversePosition (p (flipCutEdge v 1 U e))) := by
  intro F finite W q outside agree
  let p' (e : CutEdge v 1 Uᶜ) := DirectedSide.reversePosition (p (flipCutEdge v 1 U e))
  let r (d : CutEdge v 1 Wᶜ) := DirectedSide.reversePosition (q (flipCutEdge v 1 W d))
  have opposite (x) (hx : x ∉ F) : x ∈ U ↔ x ∈ Wᶜ := by
    constructor
    · exact fun inside other => ((outside x hx).mpr other) inside
    · intro h
      by_contra absent
      exact h ((outside x hx).mp absent)
  have agree' (e : CutEdge v 1 U) (d : CutEdge v 1 Wᶜ) (same : e.val = d.val)
      (off : e.val ∉ touchingEdges (liftedGraph v (1 : G)) F) : p e = r d := by
    let e' := (flipCutEdge v 1 U).symm e
    let d' := flipCutEdge v 1 W d
    have same' : e'.val = d'.val := congrArg Prod.swap same
    have off' : e'.val ∉ touchingEdges (liftedGraph v (1 : G)) F := by
      rintro ⟨adj,h⟩
      exact off ⟨adj.symm,h.symm⟩
    have old := congrArg DirectedSide.reversePosition (agree e' d' same' off')
    change DirectedSide.reversePosition (p' e') = r d at old
    simpa [p',e'] using old
  have comp := minimum F finite Wᶜ r opposite agree'
  rw [localCutWeight_complement] at comp
  change localCutWeight (liftedGraph v (1 : G)) F Uᶜ ≤ localCutWeight (liftedGraph v (1 : G)) F W ∧
    (localCutWeight (liftedGraph v (1 : G)) F Uᶜ = localCutWeight (liftedGraph v (1 : G)) F W →
      localCutLength v 1 finite p' ≤ localCutLength v 1 finite q)
  rw [localCutWeight_complement,localCutLength_complement]
  refine ⟨comp.1,fun h => ?_⟩
  have length := comp.2 h
  rw [show localCutLength v 1 finite r = localCutLength v 1 finite q from localCutLength_complement v 1 finite q] at length
  exact length

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_complement
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.complement
