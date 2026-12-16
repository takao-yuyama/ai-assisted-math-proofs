import WNGrammarGeometry
import WNGrammarCommensuratorFG
import WNBoundedFiniteAction
import WNPlaneNormalizerDisjoint
import WNGeometryBoundaryCut

/-! Geometry of the actual word problem after eliminating finite
generation of commensurators from the premises. -/
namespace WellNestedWordProblem.Classification
open WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GrammarDifferences (read)
open VirtualCentralizer
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem geometry_of_finite_action (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) : (∃C,Rips.FourPoint (wordDistance m) C) ∧ CubicalWallData m :=
  grammar_geometry m wp finite (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp finite)

theorem geometry_of_disjoint_growth (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (growth:FreeLift.DisjointGrowth G) : (∃C,Rips.FourPoint (wordDistance m) C) ∧ CubicalWallData m :=
  geometry_of_finite_action m wp (FreeLift.finite_action_of_disjoint_growth WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp growth)

theorem geometry_of_torsionfree_index (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (N:Subgroup G) [N.FiniteIndex] (free:∀x∈N,IsOfFinOrder x→x=1) :
    (∃C,Rips.FourPoint (wordDistance m) C) ∧ CubicalWallData m :=
  geometry_of_finite_action m wp (finite_action_of_torsionfree_index N free)

theorem boundary_of_finite_action (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) : ∃D:Set (Boundary (wordDistance m) (1:G)),
      D.Countable ∧ TotallySeparatedSpace (Dᶜ:Set (Boundary (wordDistance m) (1:G))) := by
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp finite
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp finite)
  exact marked_grammar_boundary m P sound big wp law

theorem puncture_of_finite_action (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) [ConnectedSpace (Boundary (wordDistance m) (1:G))]
    [Nontrivial (Boundary (wordDistance m) (1:G))] [LocallyPathConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃p:Boundary (wordDistance m) (1:G),∃e f:PunctureEnds.EndAt p,e≠f := by
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ := marked_presentation m wp finite
    (CommensuratorSpines.commensurator_fg (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp finite)
  exact marked_grammar_puncture m P sound big wp law

#print axioms geometry_of_finite_action
#print axioms geometry_of_torsionfree_index
#print axioms boundary_of_finite_action
#print axioms puncture_of_finite_action
end WellNestedWordProblem.Classification
