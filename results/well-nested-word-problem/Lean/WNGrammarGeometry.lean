import WNGrammarMarkedPresentation
import WNGeometryCubicalOrbits

/-! The two algebraic steps suffice for the geometric conclusions of the
classification argument, starting at the word problem itself. -/
namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GrammarDifferences (read)
section
attribute [local instance] Electric.Combing.toGroup
open Classical in
def CubicalWallData {G T:Type} [MullerSchupp.GroupComparisons.GroupLaw G] {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) : Prop :=
    ∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∀v:Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) v →
        (∃Q,IsQuasiconvex m (orientationStabilizer v) Q) ∧ FreeSub (orientationStabilizer v)) ∧
      ∃reps:Finset (Finset (Orientation seeds)),∀c:Finset (Orientation seeds),IsDualCube c →
        (∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v) → ∃g:G,c.image (translateChoice g)∈reps
end

attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem grammar_geometry (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (finite:VirtualCentralizer.FiniteAction G)
    (fg:∀g:G,MullerSchupp.ParentCosets.InfiniteOrder g→(ShortCoset.commensuratorSubgroup g).FG) :
    (∃C,Rips.FourPoint (wordDistance m) C) ∧ CubicalWallData m := by
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp finite fg
  exact ⟨(OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law).2.2,
    marked_grammar_cocompact m P sound big wp law⟩

#print axioms grammar_geometry
end WellNestedWordProblem.Classification
