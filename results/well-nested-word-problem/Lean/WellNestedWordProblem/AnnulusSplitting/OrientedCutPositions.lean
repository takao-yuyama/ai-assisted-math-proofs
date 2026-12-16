import WellNestedWordProblem.AnnulusSplitting.CutNormalPattern
import WNNormalPatternHyperbolicLength

/-! The coordinates of a cut point can be measured from the inside
or in the fixed parametrization of the underlying simplicial edge. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusOrientedCutPositions {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

/-- Switch between the fixed edge coordinate and the coordinate that
starts at the inside vertex of a cut edge. -/
def cutCoordinate (e : CutEdge v a S) (t : EdgePosition) : EdgePosition :=
  if (edgeFirst (cutEdgeCell v a S e).base).val = e.val.1.1 then t
  else DirectedSide.reversePosition t

@[simp] theorem cutCoordinate_cutCoordinate (e : CutEdge v a S) (t : EdgePosition) :
    cutCoordinate v a e (cutCoordinate v a e t) = t := by
  unfold cutCoordinate
  split_ifs <;> simp

/-- In an ideal triangle, using the cut direction gives the same point
as converting to the fixed coordinate of the lifted edge. -/
theorem idealSide_point_in_cut_direction {f : CoverCell v a 3} {e : CutEdge v a S}
    (inc : (cutEdgeCell v a S e).Incidence f) {i j : f.base.val}
    (first : liftedCellVertex v a f i = e.val.1) (last : liftedCellVertex v a f j = e.val.2)
    (different : i ≠ j) (t : EdgePosition) :
    (idealSide f.base (cutEdgeCell v a S e).base inc.base_subset).point (cutCoordinate v a e t) =
      (DirectedSide.between (triangleCorners f.base i) (triangleCorners f.base j)
        (fun eq => different ((triangleCorners f.base).injective eq))).point t := by
  classical
  let E := (cutEdgeCell v a S e).base
  have hfirst : i.val = e.val.1.1 := congrArg Prod.fst first
  have hlast : j.val = e.val.2.1 := congrArg Prod.fst last
  have endpoints : E.val = {i.val,j.val} := by
    rw [hfirst,hlast]
    exact cutEdgeCell_vertices v a S e
  have different_base : i.val ≠ j.val := fun eq => different (Subtype.ext eq)
  let A : f.base.val := ⟨(edgeFirst E).val,inc.base_subset (edgeFirst E).property⟩
  let B : f.base.val := ⟨(edgeLast E).val,inc.base_subset (edgeLast E).property⟩
  have vertexA : A = i ∨ A = j := by
    have mem := (congrArg (fun t : Finset V => A.val ∈ t) endpoints).mp (edgeFirst E).property
    rw [Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.imp Subtype.ext Subtype.ext
  have vertexB : B = i ∨ B = j := by
    have mem := (congrArg (fun t : Finset V => B.val ∈ t) endpoints).mp (edgeLast E).property
    rw [Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.imp Subtype.ext Subtype.ext
  have separate : A ≠ B := fun eq => edgeFirst_ne_edgeLast E (congrArg (fun t : f.base.val => t.val) eq)
  change (DirectedSide.between (triangleCorners f.base A) (triangleCorners f.base B) _).point
    (if A.val = e.val.1.1 then t else DirectedSide.reversePosition t) = _
  rcases vertexA with hi | hj
  · have hl : B = j := vertexB.resolve_left (fun eq => separate (hi.trans eq.symm))
    simp [hi,hl,hfirst]
  · have hf : B = i := vertexB.resolve_right (fun eq => separate (hj.trans eq.symm))
    simp [hj,hf,← hfirst,different_base.symm,DirectedSide.between_point_reversePosition]

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.idealSide_point_in_cut_direction
