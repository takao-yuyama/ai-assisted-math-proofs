import WNGeometryBoundaryCompact
import WNGeometryPunctureBranches
import Mathlib.Topology.Metrizable.Uniformity

/-! A connected, locally connected, nontrivial ordinary boundary computed
from the marked grammar has a local cut point. The punctured boundary has
two distinct Freudenthal ends. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
open Set TopologicalSpace Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem marked_grammar_cut (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [Nontrivial (Boundary (wordDistance m) (1:G))]
    [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃ U:Set (Boundary (wordDistance m) (1:G)), IsOpen U ∧ IsConnected U ∧ ∃p∈U, ¬IsPreconnected (U \ {p}) := by
  let X := Boundary (wordDistance m) (1:G)
  obtain ⟨_,_,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨compact,metrizable⟩ := compact_metrizable m C hyp
  let _ : CompactSpace X := compact
  let _ : MetrizableSpace X := metrizable
  let _ : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨D,count,sep⟩ := marked_grammar_boundary m P sound big wp law
  let _ : TotallySeparatedSpace (Dᶜ:Set X) := sep
  exact Punctures.local_cut_of_totally_disconnected_complement count
    (totallyDisconnectedSpace_subtype_iff.mp (inferInstanceAs (TotallyDisconnectedSpace (Dᶜ:Set X))))

theorem marked_grammar_puncture (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [Nontrivial (Boundary (wordDistance m) (1:G))]
    [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃p:Boundary (wordDistance m) (1:G), ∃e f:PunctureEnds.EndAt p, e≠f := by
  let X := Boundary (wordDistance m) (1:G)
  obtain ⟨_,_,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨compact,metrizable⟩ := compact_metrizable m C hyp
  let _ : CompactSpace X := compact
  let _ : MetrizableSpace X := metrizable
  let _ : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨U,ou,conn,p,hp,cut⟩ := marked_grammar_cut m P sound big wp law
  exact ⟨p,PunctureEnds.ends_at_local_cut_lc ou conn p hp cut⟩

#print axioms marked_grammar_puncture
end WellNestedWordProblem.Geometry.RayBoundary
