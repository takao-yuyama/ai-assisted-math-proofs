import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedMarkedEndpointReturns
import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleEndpointPhases

/-! A finite return quotient in a prepared endpoint development
gives its ambient phase, including trivial returns on every
other lift of a boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V Q : Type} [GroupLaw G] [MulAction G V] [Group Q] [finiteQuotient : Finite Q]
variable {X : SimpleGraph V} {seeds : List (Set G)}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable [Fact (WNPlane.TreeAction.Preserves G X)]
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds)
local notation "Bank" => (transverseDualBank project tree distinct included)
variable (e : X.Dart) (b : Bool)
local notation "A" => (MulAction.stabilizer G (vertexClass G (chosenEndpoint e.fst e.snd b)).out)
local notation "H" => (edgeGroup G e.fst e.snd)
local notation "v" => (vertexClass G (chosenEndpoint e.fst e.snd b))
local notation "p" => (markedIncidentDart moves e.adj v ⟨b,rfl⟩)
local notation "η" => (endpointIncidence (G:=G) e.fst e.snd b)
variable {S : Subgroup (edgeGroup G e.fst e.snd)} {root : atVertexChamber tree project distinct included (vertexClass G (chosenEndpoint e.fst e.snd b)).out}
variable (P : MarkedEndpointDevelopment tree moves project projectMoves distinct included disc e b S root)
local notation "M" => P.deck
local notation "Xc" => P.chart.localModel
local notation "o" => P.chart.base
local notation "Y" => (developedIncidentCarrier tree moves project projectMoves distinct included disc e b P)
local notation "form" => P.chart.groupChart
local notation "f" => (P.chart.markedTraceToDeck η S P.trace)
local instance instFiniteVAtVertexChamberOutVertexClassChosenEndpointFstSndChart_wNMSQTMarkedAmbientReturnPhase : Finite P.chart.V := P.chart.finiteV
local instance instFintypeLAtVertexChamberOutVertexClassChosenEndpointFstSndChart_wNMSQTMarkedAmbientReturnPhase : Fintype P.chart.L := P.chart.finiteL
local instance instMulActionSubtypeMemSubgroupStabilizerOutVertexClassChosenEndpointFstSndIncidentDart_wNMSQTMarkedAmbientReturnPhase : MulAction A (IncidentDart (X:=X) (v).out) :=
  incidentDartAction (Fact.out : WNPlane.TreeAction.Preserves G X) (v).out
variable {T₀ : Subgroup S}
variable (J : Subgroup (Artin P.chart.E)) [J.FiniteIndex]
variable (W : PreparedDeckElevationReturn P.chart.localModel P.chart.base P.deck P.chart.groupChart
  (developedIncidentCarrier tree moves project projectMoves distinct included disc e b P)
  (markedIncidentDart moves e.adj (vertexClass G (chosenEndpoint e.fst e.snd b)) ⟨b,rfl⟩)
  (P.chart.markedTraceToDeck (endpointIncidence (G:=G) e.fst e.snd b) S P.trace) J T₀)
variable (π : Artin (adj W.model.boundary.preferred.model.Y)→*Q)
local notation "raw" => (markedReturnKernel Xc o J W.model.boundary π)

include finiteQuotient in
def ambientPhaseOfPreparedReturn (allBank : ∀ d, (Bank d).Nonempty) :
    AmbientPhaseReturn moves e b (((raw).comap W.model.boundary.groupMap).map S.subtype) := by
  let _ := P.index
  let K := basedAmbientDeck Xc o M form J
  let L := vertexCompletionPreKernel Xc o M form J W.model.boundary
  let R := vertexCompletionReturnKernel Xc o M form J W.model.boundary π
  let _ : (raw).FiniteIndex := deck_completion_full_kernel_finite_index Xc o J W.model.boundary.preferred _
  refine {
    wallDeck := K
    vertexKernel := L
    fullKernel := R
    finite := finite_index_of_ambient_deck_kernel Xc o M form raw
    restriction := ?_
    closed := vertex_completion_return_kernel_closed Xc o M form J W.model.boundary π
    controls := ?_ }
  · exact return_trace_of_ambient_deck_kernel Xc o M form η S P.trace W.model.boundary.groupMap
      (fun h=>by
        apply Subtype.ext
        rw [W.model.groupMap]
        exact P.chart.marked_trace_value η S P.trace h) raw
  · intro d a fixes before avoid
    apply preserve_other_elevation_in_ambient_vertex Xc o M form J W.model.boundary π Y
      P.chart.ir (developed_incident_carrier_moves tree moves project projectMoves distinct included disc e b P) ?_ ?_
      fixes before (W.vanishes d avoid)
    · intro d
      exact P.chart.boundary_chart_convex (Bank d.val)
        (transverse_dual_bank_convex project tree distinct included d.val)
    · intro d
      obtain ⟨y,hy⟩ := allBank d.val
      exact ⟨_,(P.chart.boundaryChart (Bank d.val)
        (incident_bank_in_endpoint_chamber tree project distinct included e b d) ⟨y,hy⟩).property⟩

theorem ambient_phase_trace_is_deep
    (N : FiniteIndexNormalSubgroup A)
    (small : (raw).comap W.model.boundary.groupMap ≤
      (N.comap (deckMapIntoVertex Xc o M form)).toSubgroup.comap W.model.boundary.groupMap) :
    ((raw).comap W.model.boundary.groupMap).map S.subtype ≤ N.toSubgroup.comap η :=
  return_trace_below_ambient_normal_kernel Xc o M form η S W.model.boundary.groupMap
    (fun h=>by
        apply Subtype.ext
        rw [W.model.groupMap]
        exact P.chart.marked_trace_value η S P.trace h) raw N small

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.ambientPhaseOfPreparedReturn
