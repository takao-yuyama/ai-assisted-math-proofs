import WNQuotientFiniteAction
import WNGrammarGeometryFromAction
import WNGeometrySchreierEnds
import WNGroupClassification
import Mathlib.Algebra.Group.Ext
import WNGeometryPolePair
import WNDehnPresentation

/-! Geometric conclusions for the actual finite well-nested word problem,
including ordinary hyperbolicity and coherence, with no condition on
commensurators or on locally finite subgroups. -/
namespace WellNestedWordProblem.Classification
open WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G H T:Type} [Group G] [Group H] {ev:T→G}

private theorem align_zpow (g:G) (z:Int) : (letI := Electric.Combing.toGroup G; g^z) = g^z :=
  congrArg (fun S:Group G=>letI:=S; g^z) (show Electric.Combing.toGroup G = (inferInstance:Group G) from Group.ext rfl)

private theorem align_npow (g:G) (n:Nat) : (letI := Electric.Combing.toGroup G; g^n) = g^n :=
  congrArg (fun S:Group G=>letI:=S; g^n) (show Electric.Combing.toGroup G = (inferInstance:Group G) from Group.ext rfl)

theorem geometric_conclusions (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) :
    (∃C,Rips.FourPoint (wordDistance m) C) ∧ CubicalWallData m :=
  geometry_of_finite_action m wp (WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp)

theorem boundary (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) :
    ∃D:Set (Boundary (wordDistance m) (1:G)),D.Countable ∧ TotallySeparatedSpace (Dᶜ:Set _) :=
  boundary_of_finite_action m wp (WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp)

theorem one_ended_frontier [Infinite G] (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (ends:OneEnded ev) :
    ∃ (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (p:Boundary (wordDistance m) (1:G)) (h:G),
      Function.Injective (fun z:Int=>h^z) ∧ Shadows m (repr p) (fun n=>h^n) ∧
      (boundaryAction m C hyp h) p=p ∧ Geometry.RayBoundary.SplitNeighborhood p := by
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  have found := rational_frontier m P sound big wp law ends
  simpa only [align_zpow,align_npow] using found

theorem one_ended_cut_pair [Infinite G] (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (ends:OneEnded ev)
    [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃(g:G) (p q:Boundary (wordDistance m) (1:G)),p≠q ∧ Function.Injective (fun z:Int=>g^z) ∧
      Shadows m (repr p) (fun n=>g^n) ∧ Shadows m (repr q) (fun n=>g⁻¹^n) ∧ ¬IsPreconnected ({p,q}:Set _)ᶜ := by
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  have found := marked_cut_pair m P sound big wp law ends
  simpa only [align_zpow,align_npow] using found

theorem cyclic_relative_ends [Infinite G] (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (ends:OneEnded ev)
    [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃h:G,Function.Injective (fun z:Int=>h^z) ∧ Nontrivial (Schreier.graph m h).end := by
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  have found := Schreier.marked_relative_ends m P sound big wp law ends
  simpa only [align_zpow,align_npow] using found

theorem linear_dehn (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) :
    ∃(rels:List (FreeGroup T)) (L:Nat),(∀r∈rels,FreeGroup.lift ev r=1) ∧
      ∀w:List (T×Bool), FreeGroup.lift ev (Electric.Combing.ordinaryWord w)=1 ↔
        ∃vs:List (FreeGroup T),vs.length ≤ L*w.length ∧
          (∀v∈vs,Electric.Combing.SignedConjugate rels v) ∧ Electric.Combing.ordinaryWord w=vs.prod := by
  let fin := WellNestedWordProblem.Quotient.FixedGrid.finite_action (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp fin
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp fin)
  exact Electric.Combing.ordinary_linear_dehn m P big (OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law).2.1

theorem coherence (wp:HasWellNestedWordProblem G) (i:H→*G) (inj:Function.Injective i) [Group.FG H] :
    Group.IsFinitelyPresented H := by
  obtain ⟨A,e,⟨mg⟩,w⟩ := wp
  obtain ⟨T,v,⟨mark⟩⟩ := fg_marking H
  have m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  have small := subgroup_word_problem (val:=MullerSchupp.FreeWordProblem.letter v) mg m.letters m.all i inj (map_one i) (map_mul i) w
  obtain ⟨rels,L,valid,dehn⟩ := linear_dehn m small
  exact finite_presentation_of_dehn m rels L valid dehn

#print axioms geometric_conclusions
#print axioms one_ended_cut_pair
#print axioms coherence
end WellNestedWordProblem.Classification
