import WellNestedWordProblem.AnnulusSplitting.PositionedCutFace
import WellNestedWordProblem.AnnulusSplitting.EdgeCharts

/-! The sign induced on a common crossed edge is independent of the
incident triangle. Its zero occurs at the projective side parameter. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPositionedCutEdge {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

/-- On a cut edge oriented from inside to outside, the face level is
positive before the cut point and negative after it. -/
theorem cutFaceLevel_on_cutEdge (p : CutEdge v a S → EdgePosition) {e : CutEdge v a S}
    {f : CoverCell v a 3} (inc : (cutEdgeCell v a S e).Incidence f) {i j : f.base.val}
    (first : liftedCellVertex v a f i = e.val.1) (last : liftedCellVertex v a f j = e.val.2)
    (t : unitInterval) :
    let h := cutFaceLevel v a p f (simplexPath (faceVertex (K := K) i.property)
      (faceVertex (K := K) j.property) t)
    (0 < h ↔ (t : ℝ) < sideParameter (p e).val) ∧ (h < 0 ↔ sideParameter (p e).val < (t : ℝ)) := by
  let τ := sideParameter (p e).val
  have ht := sideParameter_mem (p e).property
  let t₀ : unitInterval := ⟨τ,ht.1.le,ht.2.le⟩
  let x := faceVertex (K := K) i.property
  let y := faceVertex (K := K) j.property
  let L := cutFaceLevel v a p f x
  let R := cutFaceLevel v a p f y
  have positive : 0 < L := (cutFaceLevel_vertex v a p f i).1.mpr (first.symm ▸ e.property.2.1)
  have negative : R < 0 := (cutFaceLevel_vertex v a p f j).2.mpr (last.symm ▸ e.property.2.2)
  have slope : R - L < 0 := sub_neg.mpr (lt_trans negative positive)
  have hit : liftedEdgePoint v a e.property.1 t₀ ∈ cutGeodesicTrace v a p :=
    liftedEdgePoint_mem_cutGeodesicTrace v a p e
  rw [liftedEdgePoint_eq_face_path v a e.property.1 inc first last] at hit
  have zero : cutFaceLevel v a p f (simplexPath x y t₀) = 0 :=
    (cutFaceLevel_eq_zero_iff v a p f _).mpr hit
  have value : cutFaceLevel v a p f (simplexPath x y t) = ((t : ℝ) - τ) * (R - L) := by
    have difference :
        cutFaceLevel v a p f (simplexPath x y t) - cutFaceLevel v a p f (simplexPath x y t₀) =
          ((t : ℝ) - τ) * (R - L) := by
      rw [cutFaceLevel_simplexPath,cutFaceLevel_simplexPath]
      change (1 - (t : ℝ)) * L + (t : ℝ) * R - ((1 - τ) * L + τ * R) = _
      ring
    rw [zero,sub_zero] at difference
    exact difference
  change (0 < cutFaceLevel v a p f (simplexPath x y t) ↔ (t : ℝ) < τ) ∧
    (cutFaceLevel v a p f (simplexPath x y t) < 0 ↔ τ < (t : ℝ))
  rw [value,mul_pos_iff,mul_neg_iff]
  simp [slope,not_lt_of_gt slope,sub_pos,sub_neg]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_on_cutEdge
