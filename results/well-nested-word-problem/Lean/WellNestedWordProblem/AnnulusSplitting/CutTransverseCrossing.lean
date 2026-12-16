import WellNestedWordProblem.AnnulusSplitting.CutFaceLength
import WNNormalPatternIdealUncrossing

/-! Detecting transverse crossings of the cut arcs in a lifted face. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped UpperHalfPlane

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutTransverseCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B S : Set (V × Geometry.Schreier.Vertex a)}

abbrev CutGerm (S : Set (V × Geometry.Schreier.Vertex a)) :=
  Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge

def cutGermPoint (p : CutEdge v a S → EdgePosition) (g : CutGerm v a S) : ℍ :=
  (idealSide g.face.base (cutEdgeCell v a S g.vertex).base g.property.base_subset).point
    (cutCoordinate v a g.vertex (p g.vertex))

def cutFaceChordsCross (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)
    (f : CoverCell v a 3) : Prop :=
  ∃ (g : CutGerm v a A) (h : CutGerm v a B), g.face = f ∧ h.face = f ∧
    ChordsCross (cutGermPoint v a pA g) (cutGermPoint v a pA ((cutNormalType v a A).other g))
      (cutGermPoint v a pB h) (cutGermPoint v a pB ((cutNormalType v a B).other h))

theorem cutFaceChordsCross_symm {pA : CutEdge v a A → EdgePosition} {pB : CutEdge v a B → EdgePosition}
    {f : CoverCell v a 3} (cross : cutFaceChordsCross v a pA pB f) : cutFaceChordsCross v a pB pA f := by
  obtain ⟨g,h,hg,hh,hit⟩ := cross
  exact ⟨h,g,hh,hg,hit.symm⟩

/-- If a cut has an arc in a face, its colouring takes both values there. -/
theorem cutFaceChordsCross_not_constant {pA : CutEdge v a A → EdgePosition}
    {pB : CutEdge v a B → EdgePosition} {f : CoverCell v a 3}
    (cross : cutFaceChordsCross v a pA pB f) :
    ¬ ((∀ i : f.base.val, liftedCellVertex v a f i ∈ A) ∨
      (∀ i : f.base.val, liftedCellVertex v a f i ∉ A)) := by
  obtain ⟨g,_,face,_,_⟩ := cross
  have inc : (cutEdgeCell v a A g.vertex).Incidence f := face ▸ g.property
  obtain ⟨i,j,left,right⟩ := (cutEdgeCell_incident_iff v a A).1 inc
  intro uniform
  rcases uniform with inside | outside
  · exact g.vertex.property.2.2 (right ▸ inside j)
  · exact outside i (left.symm ▸ g.vertex.property.2.1)

theorem cutFaceChordsCross_at {pA : CutEdge v a A → EdgePosition}
    {pB : CutEdge v a B → EdgePosition} {f : CoverCell v a 3}
    (cross : cutFaceChordsCross v a pA pB f)
    (g : CutGerm v a A) (h : CutGerm v a B) (hg : g.face = f) (hh : h.face = f) :
    ChordsCross (cutGermPoint v a pA g) (cutGermPoint v a pA ((cutNormalType v a A).other g))
      (cutGermPoint v a pB h) (cutGermPoint v a pB ((cutNormalType v a B).other h)) := by
  obtain ⟨g',h',hg',hh',hit⟩ := cross
  rcases cutGerm_eq_or_other_of_same_face v a A g' g (hg.trans hg'.symm) with rfl | gr
  · rcases cutGerm_eq_or_other_of_same_face v a B h' h (hh.trans hh'.symm) with rfl | hr
    · exact hit
    · rw [hr,(cutNormalType v a B).other_other h']
      exact hit.reverse_second
  · rw [gr,(cutNormalType v a A).other_other g']
    rcases cutGerm_eq_or_other_of_same_face v a B h' h (hh.trans hh'.symm) with rfl | hr
    · exact hit.reverse_first
    · rw [hr,(cutNormalType v a B).other_other h']
      exact hit.reverse_first.reverse_second

private def germAtCrossingEdge {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) : CutGerm v a S :=
  ⟨(faceCrossingEdge v a S hi hj,f),faceCrossingEdge_incident v a S hi hj⟩

/-- The hyperbolic endpoint in a mixed face, in the direction of its cut edge. -/
def faceCrossingPoint (p : CutEdge v a S → EdgePosition)
    {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) : ℍ := by
  have different : i ≠ j := fun eq => hj (eq ▸ hi)
  exact (DirectedSide.between (triangleCorners f.base i) (triangleCorners f.base j)
    (fun eq => different ((triangleCorners f.base).injective eq))).point (p (faceCrossingEdge v a S hi hj))

private theorem cutGermPoint_at (p : CutEdge v a S → EdgePosition)
    {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) :
    cutGermPoint v a p (germAtCrossingEdge v a hi hj) = faceCrossingPoint v a p hi hj := by
  have different : i ≠ j := fun eq => hj (eq ▸ hi)
  exact idealSide_point_in_cut_direction v a (faceCrossingEdge_incident v a S hi hj) rfl rfl different _

private theorem other_germAtCrossingEdge {f : CoverCell v a 3} {i j k l : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S)
    (hk : liftedCellVertex v a f k ∈ S) (hl : liftedCellVertex v a f l ∉ S)
    (different : (i,j) ≠ (k,l)) :
    (cutNormalType v a S).other (germAtCrossingEdge v a hi hj) = germAtCrossingEdge v a hk hl := by
  rcases cutGerm_eq_or_other_of_same_face v a S (germAtCrossingEdge v a hi hj)
      (germAtCrossingEdge v a hk hl) rfl with same | other
  · exfalso
    apply different
    have eq := congrArg (fun g : CutGerm v a S => g.vertex.val) same.symm
    exact Prod.ext (Subtype.ext (congrArg (fun pair => pair.1.1) eq))
      (Subtype.ext (congrArg (fun pair => pair.2.1) eq))
  · exact other.symm

theorem cutFaceChordsCross_at_edges
    {pA : CutEdge v a A → EdgePosition} {pB : CutEdge v a B → EdgePosition}
    {f : CoverCell v a 3} (cross : cutFaceChordsCross v a pA pB f)
    {i j k l r s t u : f.base.val}
    (hi : liftedCellVertex v a f i ∈ A) (hj : liftedCellVertex v a f j ∉ A)
    (hk : liftedCellVertex v a f k ∈ A) (hl : liftedCellVertex v a f l ∉ A)
    (hr : liftedCellVertex v a f r ∈ B) (hs : liftedCellVertex v a f s ∉ B)
    (ht : liftedCellVertex v a f t ∈ B) (hu : liftedCellVertex v a f u ∉ B)
    (left : (i,j) ≠ (k,l)) (right : (r,s) ≠ (t,u)) :
    ChordsCross (faceCrossingPoint v a pA hi hj) (faceCrossingPoint v a pA hk hl)
      (faceCrossingPoint v a pB hr hs) (faceCrossingPoint v a pB ht hu) := by
  have atEdges := cutFaceChordsCross_at v a cross
    (germAtCrossingEdge v a hi hj) (germAtCrossingEdge v a hr hs) rfl rfl
  rw [other_germAtCrossingEdge v a hi hj hk hl left,
    other_germAtCrossingEdge v a hr hs ht hu right] at atEdges
  simpa only [cutGermPoint_at] using atEdges

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceChordsCross_at_edges
