import WNGrammarGeometryFromAction
import WNGeometryBoundaryEnds
import WNPlaneHyperbolicTorsion
import WNGroupClassification

/-! A one-ended hyperbolic subgroup whose locally connected boundary
has no local cut point obstructs a well-nested word problem in the
ambient group. The subgroup need not be quasiconvex in that group. -/
namespace WellNestedWordProblem.Classification
open WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G H T:Type} [Group G] [Group H] {ev:T→H}

theorem one_ended_local_cut [Infinite H] (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (finite:VirtualCentralizer.FiniteAction H)
    (ends:OneEnded ev) [LocallyConnectedSpace (Boundary (wordDistance m) (1:H))] :
    ∃U:Set (Boundary (wordDistance m) (1:H)),IsOpen U ∧ IsConnected U ∧ ∃p∈U,¬IsPreconnected (U \ {p}) := by
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp finite
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp finite)
  obtain ⟨C,hyp⟩ := (OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law).2.2
  let _ : ConnectedSpace (Boundary (wordDistance m) (1:H)) := connected_boundary m C hyp ends
  let _ : Nontrivial (Boundary (wordDistance m) (1:H)) := nontrivial_boundary m C hyp (unbounded_of_infinite m)
  exact marked_grammar_cut m P sound big wp law

theorem no_cut_subgroup_obstruction [Infinite H] (i:H→*G) (inj:Function.Injective i)
    (m:MullerSchupp.CenterGeometry.Marking ev) {C:Nat} (hyp:Rips.FourPoint (wordDistance m) C)
    (ends:OneEnded ev) [LocallyConnectedSpace (Boundary (wordDistance m) (1:H))]
    (no:∀U:Set (Boundary (wordDistance m) (1:H)),IsOpen U→IsConnected U→∀p∈U,IsPreconnected (U \ {p})) :
    ¬HasWellNestedWordProblem G := by
  rintro ⟨V,a,⟨ma⟩,wp⟩
  have small := subgroup_word_problem (val:=ev) ma m.letters m.all i inj (map_one i) (map_mul i) wp
  obtain ⟨U,ou,conn,p,hp,cut⟩ := one_ended_local_cut m small (HyperbolicTorsion.finite_action m hyp) ends
  exact cut (no U ou conn p hp)

#print axioms no_cut_subgroup_obstruction
end WellNestedWordProblem.Classification
