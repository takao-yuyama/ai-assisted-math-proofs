import WellNestedWordProblem.CubicalGeometry.TorsionQuotients
import WNGrammarGeometryFromAction
import WNQuotientFiniteAction

/-! The local finite torsion quotients of cube stabilizers come from the
given well-nested word problem. Their indexing cubes and the orbit
separation property use the same family of walls. -/
namespace WellNestedWordProblem.Classification
open WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem cube_torsion_quotients (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) :
    ∃seeds:List (Set G),Nonempty (LocalFamily seeds) := by
  classical
  let mon := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m
  have finite := WellNestedWordProblem.Quotient.FixedGrid.finite_action mon wp
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ :=
    marked_presentation m wp finite (CommensuratorSpines.commensurator_fg mon wp finite)
  obtain ⟨_,_,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨seeds,_,⟨Q,half⟩,disc,stabs⟩ := marked_grammar_stabilizers m P sound big wp law
  obtain ⟨reps,cover⟩ := finite_cube_orbits m C hyp disc Q half
  exact ⟨seeds,local_family disc ⟨reps,fun c h=>cover c h.1 h.2⟩ (fun v h=>(stabs v h).2)⟩

#print axioms cube_torsion_quotients
end WellNestedWordProblem.Classification
