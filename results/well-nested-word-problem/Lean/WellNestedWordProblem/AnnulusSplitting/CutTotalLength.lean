import WellNestedWordProblem.AnnulusSplitting.CutLengthUncrossing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Summing the triangle-by-triangle comparison gives a comparison of
total lengths for the two replacement cuts. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutTotalLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

private theorem finite_cutGerms (cut : FiniteCut (liftedGraph v a) S) :
    Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge) := by
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  exact (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs (cutNormalType v a S)

/-- The finite set of lifted triangles met by a cut. -/
def cutFaces (cut : FiniteCut (liftedGraph v a) S) : Finset (CoverCell v a 3) := by
  classical
  let _ := finite_cutGerms v a cut
  let _ := Fintype.ofFinite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge)
  exact (Finset.univ : Finset (Germ (LiftIncidence v (Geometry.Schreier.Vertex a))
    (cutNormalType v a S).edge)).image Germ.face

theorem mem_cutFaces_iff (cut : FiniteCut (liftedGraph v a) S) (f : CoverCell v a 3) :
    f ∈ cutFaces v a cut ↔ ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence f := by
  classical
  let _ := finite_cutGerms v a cut
  let _ := Fintype.ofFinite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge)
  simp only [cutFaces,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.vertex,g.property⟩
  · rintro ⟨e,inc⟩
    exact ⟨⟨(e,f),inc⟩,rfl⟩

/-- Total hyperbolic length, with positions measured in the direction
from the inside endpoint. -/
def cutTotalLength (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition) : ℝ := by
  let _ := finite_cutGerms v a cut
  exact (cutNormalType v a S).totalLength (liftedHyperbolicCost v a) (fun e => cutCoordinate v a e (p e))

theorem cutTotalLength_eq_sum (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition)
    (faces : Finset (CoverCell v a 3)) (covers : cutFaces v a cut ⊆ faces) :
    cutTotalLength v a cut p = ∑ f ∈ faces, cutFaceLength v a S p f := by
  classical
  let s := cutNormalType v a S
  let L (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) :=
    s.germLength (liftedHyperbolicCost v a) (fun e => cutCoordinate v a e (p e)) g
  let _ := finite_cutGerms v a cut
  let _ := Fintype.ofFinite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge)
  have images (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge)
      (_ : g ∈ (Finset.univ : Finset (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge))) :
      g.face ∈ faces :=
    covers ((mem_cutFaces_iff v a cut g.face).2 ⟨g.vertex,g.property⟩)
  change (∑ g, L g) / 2 = _
  rw [← Finset.sum_fiberwise_of_maps_to images L,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  by_cases present : ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence f
  · obtain ⟨e,inc⟩ := present
    let g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge := ⟨(e,f),inc⟩
    have fibre : Finset.univ.filter (fun h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge =>
        h.face = f) = {g,s.other g} := by
      ext h
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨cutGerm_eq_or_other_of_same_face v a S g h,
        fun hit => hit.elim (fun eq => eq.symm ▸ rfl) (fun eq => eq.symm ▸ s.other_face g)⟩
    have other : L (s.other g) = L g :=
      s.germLength_other _ _ (fun f e d x y => hyperbolicCost_symm f.base e.base d.base x y) g
    rw [fibre,Finset.sum_pair (s.other_ne g).symm,other,
      show cutFaceLength v a S p f = L g from cutFaceLength_eq_germ v a S p g]
    ring
  · have fibre : Finset.univ.filter (fun h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge =>
        h.face = f) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro h hmem
      exact present ⟨h.vertex,(Finset.mem_filter.mp hmem).2 ▸ h.property⟩
    rw [fibre,Finset.sum_empty,zero_div]
    simp [cutFaceLength,present]

variable {A B : Set (V × Geometry.Schreier.Vertex a)}

/-- Sorting all edge endpoints yields a global length comparison.
A strict decrease in one lifted triangle gives a strict decrease
of the total length. -/
theorem cutTotalLength_uncross
    (aCut : FiniteCut (liftedGraph v a) A) (bCut : FiniteCut (liftedGraph v a) B)
    (iCut : FiniteCut (liftedGraph v a) (A ∩ B)) (uCut : FiniteCut (liftedGraph v a) (A ∪ B))
    (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y) :
    cutTotalLength v a iCut (intersectionPositions pA pB) +
        cutTotalLength v a uCut (unionPositions pA pB) ≤
      cutTotalLength v a aCut pA + cutTotalLength v a bCut pB ∧
    ((∃ f : CoverCell v a 3, cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) →
      cutTotalLength v a iCut (intersectionPositions pA pB) +
          cutTotalLength v a uCut (unionPositions pA pB) <
        cutTotalLength v a aCut pA + cutTotalLength v a bCut pB) := by
  classical
  let faces := cutFaces v a aCut ∪ cutFaces v a bCut ∪ cutFaces v a iCut ∪ cutFaces v a uCut
  let oldLength (f : CoverCell v a 3) := cutFaceLength v a A pA f + cutFaceLength v a B pB f
  let newLength (f : CoverCell v a 3) :=
    cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
      cutFaceLength v a (A ∪ B) (unionPositions pA pB) f
  have oldSum (F : Finset (CoverCell v a 3)) (contains : faces ⊆ F) :
      cutTotalLength v a aCut pA + cutTotalLength v a bCut pB = ∑ f ∈ F, oldLength f := by
    have hasA : cutFaces v a aCut ⊆ F := fun f hf => contains (by simp [faces,hf])
    have hasB : cutFaces v a bCut ⊆ F := fun f hf => contains (by simp [faces,hf])
    rw [cutTotalLength_eq_sum v a aCut pA F hasA,cutTotalLength_eq_sum v a bCut pB F hasB]
    exact (Finset.sum_add_distrib).symm
  have newSum (F : Finset (CoverCell v a 3)) (contains : faces ⊆ F) :
      cutTotalLength v a iCut (intersectionPositions pA pB) +
          cutTotalLength v a uCut (unionPositions pA pB) = ∑ f ∈ F, newLength f := by
    have hasI : cutFaces v a iCut ⊆ F := fun f hf => contains (by simp [faces,hf])
    have hasU : cutFaces v a uCut ⊆ F := fun f hf => contains (by simp [faces,hf])
    rw [cutTotalLength_eq_sum v a iCut _ F hasI,cutTotalLength_eq_sum v a uCut _ F hasU]
    exact (Finset.sum_add_distrib).symm
  have order (f : CoverCell v a 3) : newLength f ≤ oldLength f :=
    cutFaceLength_uncross_le v a pA pB f noEdge
  constructor
  · rw [newSum faces subset_rfl,oldSum faces subset_rfl]
    exact Finset.sum_le_sum (fun f _ => order f)
  · rintro ⟨f,strict⟩
    have enlarged : faces ⊆ insert f faces := Finset.subset_insert _ _
    rw [newSum _ enlarged,oldSum _ enlarged]
    exact Finset.sum_lt_sum (fun j _ => order j) ⟨f,Finset.mem_insert_self _ _,strict⟩

/-- At lexicographically minimum cut complexity the replacement cuts
have the same weight, and no triangle can save positive length. -/
theorem cutTotalLength_uncross_minimizers
    (aCut : FiniteCut (liftedGraph v a) A) (bCut : FiniteCut (liftedGraph v a) B)
    (sameEnd : FiniteDifference A B)
    (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)
    (weightA : ∀ T, FiniteCut (liftedGraph v a) T →
      (crossingEdges (liftedGraph v a) A).ncard ≤ (crossingEdges (liftedGraph v a) T).ncard)
    (weightB : ∀ T, FiniteCut (liftedGraph v a) T →
      (crossingEdges (liftedGraph v a) B).ncard ≤ (crossingEdges (liftedGraph v a) T).ncard)
    (shortA : ∀ T (cut : FiniteCut (liftedGraph v a) T) (p : CutEdge v a T → EdgePosition),
      (crossingEdges (liftedGraph v a) T).ncard = (crossingEdges (liftedGraph v a) A).ncard →
        cutTotalLength v a aCut pA ≤ cutTotalLength v a cut p)
    (shortB : ∀ T (cut : FiniteCut (liftedGraph v a) T) (p : CutEdge v a T → EdgePosition),
      (crossingEdges (liftedGraph v a) T).ncard = (crossingEdges (liftedGraph v a) B).ncard →
        cutTotalLength v a bCut pB ≤ cutTotalLength v a cut p) :
    ∃ (iCut : FiniteCut (liftedGraph v a) (A ∩ B)) (uCut : FiniteCut (liftedGraph v a) (A ∪ B)),
      (crossingEdges (liftedGraph v a) (A ∩ B)).ncard = (crossingEdges (liftedGraph v a) A).ncard ∧
      (crossingEdges (liftedGraph v a) (A ∪ B)).ncard = (crossingEdges (liftedGraph v a) B).ncard ∧
      cutTotalLength v a iCut (intersectionPositions pA pB) = cutTotalLength v a aCut pA ∧
      cutTotalLength v a uCut (unionPositions pA pB) = cutTotalLength v a bCut pB ∧
      ∀ f : CoverCell v a 3,
        (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
            cutFaceLength v a (A ∪ B) (unionPositions pA pB) f =
          cutFaceLength v a A pA f + cutFaceLength v a B pB f) ∧
        ¬ cutFaceChordsCross v a pA pB f := by
  let _ := graphLocallyFinite v a
  obtain ⟨iCut,uCut,wi,wu,noEdge⟩ := aCut.uncross_minimum bCut sameEnd weightA weightB
  obtain ⟨weak,strict⟩ := cutTotalLength_uncross v a aCut bCut iCut uCut pA pB noEdge
  have bot := shortA _ iCut (intersectionPositions pA pB) wi
  have top := shortB _ uCut (unionPositions pA pB) wu
  refine ⟨iCut,uCut,wi,wu,by linarith only [bot,top,weak],by linarith only [bot,top,weak],?_⟩
  intro f
  have not_shorter : ¬ (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
      cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) :=
    fun lt => (strict ⟨f,lt⟩).not_ge (add_le_add bot top)
  exact ⟨le_antisymm (cutFaceLength_uncross_le v a pA pB f noEdge) (le_of_not_gt not_shorter),
    fun crossing => not_shorter (cutFaceLength_uncross_lt_of_transverse_crossing v a pA pB f noEdge crossing)⟩

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutTotalLength_eq_sum
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutTotalLength_uncross
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutTotalLength_uncross_minimizers
