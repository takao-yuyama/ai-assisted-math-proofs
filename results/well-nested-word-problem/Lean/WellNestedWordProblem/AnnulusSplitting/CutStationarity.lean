import WellNestedWordProblem.AnnulusSplitting.AlignShortestCuts
import WNNormalPatternIdealFirstVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! At a shortest cut, moving one edge endpoint gives zero total
first variation. The triangle contributions are differentiable. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutStationarity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

def moveCutEndpoint (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) (s : ℝ) :
    CutEdge v a S → EdgePosition := by
  classical
  exact Function.update p e (positionAtArclength s)

@[simp] theorem moveCutEndpoint_at (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) (s : ℝ) :
    moveCutEndpoint v a p e s e = positionAtArclength s := by
  classical
  simp [moveCutEndpoint]

theorem moveCutEndpoint_off (p : CutEdge v a S → EdgePosition)
    {e d : CutEdge v a S} (different : d ≠ e) (s : ℝ) : moveCutEndpoint v a p e s d = p d := by
  classical
  simp [moveCutEndpoint,different]

theorem moveCutEndpoint_at_original (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) :
    moveCutEndpoint v a p e (sideCoordinate (p e)) = p := by
  funext d
  by_cases same : d = e
  · subst d
    simp
  · exact moveCutEndpoint_off v a p same _

/-- Agreement in a triangle survives moving the endpoint on the same
directed edge in both cuts. -/
theorem CutFaceAgreement.move_endpoint {T : Set (V × Geometry.Schreier.Vertex a)}
    {p : CutEdge v a S → EdgePosition} {q : CutEdge v a T → EdgePosition} {f : CoverCell v a 3}
    (same : CutFaceAgreement v a S p q f) {e : CutEdge v a S} {d : CutEdge v a T}
    (edge : e.val = d.val) (t : ℝ) :
    CutFaceAgreement v a S (moveCutEndpoint v a p e t) (moveCutEndpoint v a q d t) f := by
  refine ⟨same.colors,?_⟩
  intro i j hi hj
  let e' := faceCrossingEdge v a S hi hj
  let d' := faceCrossingEdge v a T ((same.colors i).mp hi) (mt (same.colors j).mpr hj)
  change moveCutEndpoint v a p e t e' = moveCutEndpoint v a q d t d'
  by_cases eq : e' = e
  · have eq' : d' = d := Subtype.ext ((congrArg Subtype.val eq).trans edge)
    rw [eq,eq',moveCutEndpoint_at,moveCutEndpoint_at]
  · have ne : d' ≠ d := fun eq' => eq (Subtype.ext ((congrArg Subtype.val eq').trans edge.symm))
    rw [moveCutEndpoint_off v a p eq,moveCutEndpoint_off v a q ne]
    exact same.positions hi hj

theorem cutFaceLength_moveCutEndpoint_eq_movingChordLength (p : CutEdge v a S → EdgePosition)
    {f : CoverCell v a 3} {i j k l : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S)
    (hk : liftedCellVertex v a f k ∈ S) (hl : liftedCellVertex v a f l ∉ S)
    (different : (i,j) ≠ (k,l)) :
    (fun t => cutFaceLength v a S
      (moveCutEndpoint v a p (faceCrossingEdge v a S hi hj) t) f) =
      movingChordLength (u := triangleCorners f.base i) (v := triangleCorners f.base j)
        (fun hit => hj ((triangleCorners f.base).injective hit ▸ hi)) (faceCrossingPoint v a p hk hl) := by
  let e := faceCrossingEdge v a S hi hj
  have ne : faceCrossingEdge v a S hk hl ≠ e := by
    intro eq
    apply different
    have endpoints := congrArg Subtype.val eq.symm
    exact Prod.ext (Subtype.ext (congrArg (fun pair => pair.1.1) endpoints))
      (Subtype.ext (congrArg (fun pair => pair.2.1) endpoints))
  funext t
  rw [← cutFaceLength_eq_dist v a S (moveCutEndpoint v a p e t) hi hj hk hl different]
  dsimp only
  rw [moveCutEndpoint_at,moveCutEndpoint_off v a p ne t]
  rfl

private theorem movingChordLength_differentiable (p : CutEdge v a S → EdgePosition)
    {f : CoverCell v a 3} {i j k l : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S)
    (hk : liftedCellVertex v a f k ∈ S) (hl : liftedCellVertex v a f l ∉ S)
    (different : (i,j) ≠ (k,l)) (s : ℝ) :
    DifferentiableAt ℝ (movingChordLength (u := triangleCorners f.base i) (v := triangleCorners f.base j)
      (fun eq => hj (((triangleCorners f.base).injective eq) ▸ hi))
      (faceCrossingPoint v a p hk hl)) s := by
  let c := triangleCorners f.base
  have ij : c i ≠ c j := fun hit => hj (c.injective hit ▸ hi)
  have il : c i ≠ c l := fun hit => hl (c.injective hit ▸ hi)
  have kj : c k ≠ c j := fun hit => hj (c.injective hit ▸ hk)
  have kl : c k ≠ c l := fun hit => hl (c.injective hit ▸ hk)
  have pairs (a b c d : Corner) (ab : a ≠ b) (ad : a ≠ d) (cb : c ≠ b) (cd : c ≠ d) :
      a = c ∨ b = d := by
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (ab rfl).elim
      | exact (ad rfl).elim
      | exact (cb rfl).elim
      | exact (cd rfl).elim
  rcases pairs (c i) (c j) (c k) (c l) ij il kj kl with same | same
  · have eq := c.injective same
    subst k
    have lj : c l ≠ c j := fun hit => different (Prod.ext rfl (c.injective hit.symm))
    exact (directed_firstVariation ij il lj s).1 (p (faceCrossingEdge v a S hk hl))
  · have eq := c.injective same
    subst l
    have ik : c i ≠ c k := fun hit => different (Prod.ext (c.injective hit) rfl)
    exact (directed_firstVariation ij ik kj s).2.1 (p (faceCrossingEdge v a S hk hl))

/-- Varying one edge endpoint leaves every nonincident face unchanged. -/
theorem cutFaceLength_moveCutEndpoint_of_not_incident (p : CutEdge v a S → EdgePosition)
    (e : CutEdge v a S) (f : CoverCell v a 3) (absent : ¬ (cutEdgeCell v a S e).Incidence f) :
    (fun t => cutFaceLength v a S (moveCutEndpoint v a p e t) f) = fun _ => cutFaceLength v a S p f := by
  funext t
  apply cutFaceLength_congr_colors v a S _ p f (fun i => Iff.rfl)
  intro i j hi hj
  apply moveCutEndpoint_off
  exact fun eq => absent (eq ▸ faceCrossingEdge_incident v a S hi hj)

theorem cutFaceLength_differentiable_moveCutEndpoint (p : CutEdge v a S → EdgePosition)
    (e : CutEdge v a S) (f : CoverCell v a 3) (s : ℝ) :
    DifferentiableAt ℝ (fun t => cutFaceLength v a S (moveCutEndpoint v a p e t) f) s := by
  classical
  by_cases inc : (cutEdgeCell v a S e).Incidence f
  · let typ := cutNormalType v a S
    let g : CutGerm v a S := ⟨(e,f),inc⟩
    let d := (typ.other g).vertex
    obtain ⟨i,j,ie,je⟩ := (cutEdgeCell_incident_iff v a S).1 inc
    obtain ⟨k,l,kd,ld⟩ := (cutEdgeCell_incident_iff v a S).1 (typ.other_incidence g)
    have hi := ie.symm ▸ e.property.2.1
    have hj := je.symm ▸ e.property.2.2
    have hk := kd.symm ▸ d.property.2.1
    have hl := ld.symm ▸ d.property.2.2
    have e_eq : faceCrossingEdge v a S hi hj = e := Subtype.ext (Prod.ext ie je)
    have d_eq : faceCrossingEdge v a S hk hl = d := Subtype.ext (Prod.ext kd ld)
    have ne : d ≠ e := fun eq => typ.other_edge g (congrArg typ.edge eq)
    have different : (i,j) ≠ (k,l) := by
      intro eq
      apply ne
      rw [← d_eq,← e_eq]
      apply Subtype.ext
      exact congrArg (fun x : f.base.val × f.base.val =>
          (liftedCellVertex v a f x.1,liftedCellVertex v a f x.2)) eq.symm
    rw [← e_eq,cutFaceLength_moveCutEndpoint_eq_movingChordLength v a p hi hj hk hl different]
    exact movingChordLength_differentiable v a p hi hj hk hl different s
  · rw [cutFaceLength_moveCutEndpoint_of_not_incident v a p e f inc]
    exact differentiableAt_const _

variable [Fintype V]

private theorem shortestCut_stationary_sum (m : ShortestCut v a S) (e : CutEdge v a S) :
    ∑ f ∈ cutFaces v a m.cut, deriv (fun t =>
      cutFaceLength v a S (moveCutEndpoint v a m.positions e t) f)
      (sideCoordinate (m.positions e)) = 0 := by
  let x := sideCoordinate (m.positions e)
  let L (t : ℝ) := cutTotalLength v a m.cut (moveCutEndpoint v a m.positions e t)
  have minimum : IsLocalMin L x := Filter.Eventually.of_forall fun t => by
    change cutTotalLength v a m.cut (moveCutEndpoint v a m.positions e x) ≤ _
    rw [moveCutEndpoint_at_original]
    exact m.shortest _ m.cut (moveCutEndpoint v a m.positions e t) rfl
  have formula : L = fun t => ∑ f ∈ cutFaces v a m.cut,
      cutFaceLength v a S (moveCutEndpoint v a m.positions e t) f := by
    funext t
    exact cutTotalLength_eq_sum v a m.cut _ _ Finset.Subset.rfl
  have variation := minimum.deriv_eq_zero
  rw [formula,deriv_fun_sum (fun f _ => cutFaceLength_differentiable_moveCutEndpoint v a m.positions e f x)] at variation
  exact variation

/-- The lifted triangles incident to a crossing edge. The cut supplies
the finiteness witness, while membership depends only on incidence. -/
def cutEdgeFaces (cut : FiniteCut (liftedGraph v a) S) (e : CutEdge v a S) : Finset (CoverCell v a 3) := by
  classical
  exact (cutFaces v a cut).filter ((cutEdgeCell v a S e).Incidence ·)

theorem mem_cutEdgeFaces_iff (cut : FiniteCut (liftedGraph v a) S) (e : CutEdge v a S) (f : CoverCell v a 3) :
    f ∈ cutEdgeFaces v a cut e ↔ (cutEdgeCell v a S e).Incidence f := by
  classical
  rw [cutEdgeFaces,Finset.mem_filter,mem_cutFaces_iff]
  exact ⟨And.right,fun inc => ⟨⟨e,inc⟩,inc⟩⟩

theorem cutEdgeFaces_congr {T : Set (V × Geometry.Schreier.Vertex a)}
    (cutS : FiniteCut (liftedGraph v a) S) (cutT : FiniteCut (liftedGraph v a) T)
    (e : CutEdge v a S) (d : CutEdge v a T) (same : e.val = d.val) :
    cutEdgeFaces v a cutS e = cutEdgeFaces v a cutT d := by
  have base : (cutEdgeCell v a S e).base = (cutEdgeCell v a T d).base := by
    apply Subtype.ext
    rw [cutEdgeCell_vertices,cutEdgeCell_vertices,same]
  have eVertex := (cutEdgeEnds v a S e).1
  have dVertex : (cutEdgeCell v a T d).HasVertex e.val.1 := by
    rw [same]
    exact (cutEdgeEnds v a T d).1
  have cells := LiftedCell.eq_of_base_and_sheet base eVertex.member dVertex.member
    (eVertex.sheet.trans dVertex.sheet.symm)
  ext f
  rw [mem_cutEdgeFaces_iff,mem_cutEdgeFaces_iff,cells]

/-- Sliding a single endpoint along its open edge has zero total
first variation, summed over just the incident faces. -/
theorem ShortestCut.stationary_at_edge (m : ShortestCut v a S) (e : CutEdge v a S) :
    ∑ f ∈ cutEdgeFaces v a m.cut e, deriv (fun t =>
      cutFaceLength v a S (moveCutEndpoint v a m.positions e t) f)
      (sideCoordinate (m.positions e)) = 0 := by
  classical
  calc
    _ = ∑ f ∈ cutFaces v a m.cut, deriv (fun t =>
        cutFaceLength v a S (moveCutEndpoint v a m.positions e t) f) (sideCoordinate (m.positions e)) := by
      rw [cutEdgeFaces,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      split_ifs with inc
      · rfl
      · rw [cutFaceLength_moveCutEndpoint_of_not_incident v a m.positions e f inc,deriv_const]
    _ = 0 := shortestCut_stationary_sum v a m e

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.stationary_at_edge
