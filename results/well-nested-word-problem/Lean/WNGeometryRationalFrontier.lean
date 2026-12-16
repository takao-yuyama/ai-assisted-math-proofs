import WNGeometryBoundaryEnds
import WNGeometryBoundaryAxis

/-! Every infinite one-ended marked-grammar group has an infinite-order
element fixing the common frontier of two boundary sides. Their common
frontier is isolated in a neighbourhood of that fixed point. This
statement uses no local connectedness hypothesis. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible Set
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

def SplitNeighborhood {X:Type} [TopologicalSpace X] (p:X) :=
  ∃ W U V:Set X, IsOpen W ∧ p∈W ∧ IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    W \ {p}⊆U∪V ∧ p∈closure U ∧ p∈closure V

theorem directional_frontier (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [Infinite G] (ends:OneEnded ev) :
    ∃ (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (p:Boundary (wordDistance m) (1:G)) (z:G) (j:J) (s:Bool),
      let h:=axisGenerator z (A.gen (A.base j)) s
      Function.Injective (fun z:Int=>h^z) ∧ Shadows m (repr p) (fun n=>h^n) ∧
      (boundaryAction m C hyp h) p=p ∧ SplitNeighborhood p := by
  let X := Boundary (wordDistance m) (1:G)
  obtain ⟨⟨B,blocked⟩,embedded,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let _ : ConnectedSpace X := connected_boundary m C hyp ends
  let _ : Nontrivial X := nontrivial_boundary m C hyp (unbounded_of_infinite m)
  obtain ⟨compact,metrizable⟩ := compact_metrizable m C hyp
  let _ : CompactSpace X := compact
  let _ : TopologicalSpace.MetrizableSpace X := metrizable
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let D := {p:X | PeripheralRay m P (repr p).pt}
  have count : D.Countable := exceptional_countable m P big C hyp
  let _ : TotallySeparatedSpace (Dᶜ:Set X) := nonperipheral_totally_separated m P sound big embedded C hyp B blocked
  have td : IsTotallyDisconnected Dᶜ := totallyDisconnectedSpace_subtype_iff.mp (inferInstanceAs (TotallyDisconnectedSpace (Dᶜ:Set X)))
  obtain ⟨p,⟨g,j,R,near⟩,split⟩ := Punctures.isolated_puncture count td
  obtain ⟨sign,shadows⟩ := peripheral_shadows m P big (repr p) g j R near
  obtain ⟨inj,axis,fix⟩ := tracks_axis_generator m C hyp p g (A.gen (A.base j)) sign (axis_injective big j) shadows
  exact ⟨C,hyp,p,g,j,sign,inj,axis,fix,split⟩

theorem rational_frontier (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [Infinite G] (ends:OneEnded ev) :
    ∃ (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (p:Boundary (wordDistance m) (1:G)) (h:G),
      Function.Injective (fun z:Int=>h^z) ∧ Shadows m (repr p) (fun n=>h^n) ∧
      (boundaryAction m C hyp h) p=p ∧ SplitNeighborhood p := by
  obtain ⟨C,hyp,p,z,j,s,ii,ps,hf,inside⟩:=directional_frontier m P sound big wp law ends
  exact ⟨C,hyp,p,axisGenerator z (A.gen (A.base j)) s,ii,ps,hf,inside⟩

#print axioms rational_frontier
end WellNestedWordProblem.Geometry.RayBoundary
