import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleMarkedOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.BaseProperCutBank
import WellNestedWordProblem.MalnormalSpecialQuotients.IndexedIncidentWallBanks

/-! Keep both incident banks when the endpoints of an edge
have the same vertex orbit. The compatible edge walls embed
into the one total proper bank on each orbit representative. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G}
variable {m : Marking ev} (mark : ∀ i : Orbit G V,OrbitMarking m i)
local instance instGroupSubtypeMemSubgroupStabilizerOut_wNMSQTMarkedVertexIncidenceBanks (i : Orbit G V) : Group (MulAction.stabilizer G i.out) :=
  @Electric.Combing.toGroup (MulAction.stabilizer G i.out)
    (@WNPlane.projectLaw (MulAction.stabilizer G i.out) (MulAction.stabilizer G i.out).toGroup)
variable (u v : V)
local instance instGroupSubtypeMemSubgroupEdgeGroup_wNMSQTMarkedVertexIncidenceBanks : Group (edgeGroup G u v) :=
  @Electric.Combing.toGroup (edgeGroup G u v)
    (@WNPlane.projectLaw (edgeGroup G u v) (edgeGroup G u v).toGroup)

def chosenEndpoint : Bool→V
  | false => u
  | true => v

abbrev IncidentEnd (i : Orbit G V) :=
  {b : Bool // vertexClass G (chosenEndpoint u v b)=i}

def endpointIncidence (b : Bool) :
    edgeGroup G u v →* MulAction.stabilizer G (vertexClass G (chosenEndpoint u v b)).out := by
  cases b
  · exact firstOrbitIncidence (G:=G) u v
  · exact secondOrbitIncidence (G:=G) u v

def incidenceAt (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) :
    edgeGroup G u v →* MulAction.stabilizer G i.out :=
  b.property ▸ endpointIncidence (G:=G) u v b.val

variable (E : CompatibleProperEdgeWalls (mark (vertexClass G u)).marking
  (mark (vertexClass G v)).marking (firstOrbitIncidence u v) (secondOrbitIncidence u v))

def endpointBank (b : Bool) : MarkedCutBank (mark (vertexClass G (chosenEndpoint u v b))).marking E.Index := by
  cases b
  · exact E.left
  · exact E.right

def incidentBankAt (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) : MarkedCutBank (mark i).marking E.Index :=
  b.property ▸ endpointBank mark u v E b.val

theorem incident_trace_at (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) (j : E.Index) :
    ((incidentBankAt mark u v E i b).stabilizing j).comap (incidenceAt u v i b)=E.group j := by
  rcases b with ⟨b,h⟩
  subst i
  cases b
  · exact E.traceL j
  · exact E.traceR j

def incidentEdgeBankMap (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) :
    CosetWall E.group ↪ (incidentBankAt mark u v E i b).Walls :=
  cosetWallEmbedding (incidenceAt u v i b) E.group
    (incidentBankAt mark u v E i b).stabilizing (incident_trace_at mark u v E i b)

theorem incident_edge_bank_map_reads (i : Orbit G V) (b : IncidentEnd (G:=G) u v i)
    (w : CosetWall E.group) (x : edgeGroup G u v) :
    (incidentBankAt mark u v E i b).wallSide (incidentEdgeBankMap mark u v E i b w)
      (incidenceAt u v i b x)=E.side w x := by
  rcases b with ⟨b,h⟩
  subst i
  cases b
  · exact E.readsL w x
  · exact E.readsR w x

set_option synthInstance.maxHeartbeats 165000 in
theorem compatible_edge_bank_in_total_vertex_bank (i : Orbit G V)
    (model : @VirtualFiniteSpecialModel (MulAction.stabilizer G i.out)
      (Electric.Combing.toGroup (MulAction.stabilizer G i.out))) :
    ∃ (J : Type) (_ : Finite J) (B : MarkedCutBank (mark i).marking J),
      (∀ r,{g | (physicalSeparators B.wallSide 1 g).ncard≤r}.Finite) ∧
      ∃ b : ∀ j : IncidentEnd (G:=G) u v i,CosetWall E.group↪B.Walls,
        (∀ j w x,B.wallSide (b j w) (incidenceAt u v i j x)=E.side w x) ∧
        ∀ j (x : edgeGroup G u v) w,b j ((cosetWallAction E.group).smul x w)=
          (cosetWallAction B.stabilizing).smul (incidenceAt u v i j x) (b j w) := by
  obtain ⟨J,finite,B,proper⟩ := virtual_special_group_has_proper_cut_bank (mark i).marking
    (mark i).δ (mark i).hyperbolic model
  let _ : Finite J := finite
  let _ : Finite E.Index := E.finiteIndex
  let P (j : IncidentEnd (G:=G) u v i) := incidentBankAt mark u v E i j
  let D := incidentWallBank P
  let W := B.sum D
  let b (j : IncidentEnd (G:=G) u v i) :=
    (incidentEdgeBankMap mark u v E i j).trans ((incidentWallEmbedding P j).trans (B.sumInr D))
  refine ⟨_,inferInstance,W,vertex_bank_with_all_incident_walls_is_proper P B proper,b,?_ ,?_⟩
  · intro j w x
    change W.wallSide (B.sumInr D (incidentWallEmbedding P j (incidentEdgeBankMap mark u v E i j w))) _=_
    rw [B.sum_right_reads,incident_wall_embedding_reads]
    exact incident_edge_bank_map_reads mark u v E i j w x
  · intro j x w
    let y := incidenceAt u v i j x
    let f := incidentEdgeBankMap mark u v E i j
    have nat : f ((cosetWallAction E.group).smul x w)=
        (cosetWallAction (P j).stabilizing).smul y (f w) :=
      coset_wall_embedding_equivariant (incidenceAt u v i j) E.group
        (P j).stabilizing (incident_trace_at mark u v E i j) x w
    change B.sumInr D (incidentWallEmbedding P j (f ((cosetWallAction E.group).smul x w)))=
      (cosetWallAction W.stabilizing).smul y (B.sumInr D (incidentWallEmbedding P j (f w)))
    exact (congrArg (fun k=>B.sumInr D (incidentWallEmbedding P j k)) nat).trans
      ((congrArg (B.sumInr D) (incident_wall_embedding_moves P j y (f w))).trans
        (B.sum_right_moves D y _))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.compatible_edge_bank_in_total_vertex_bank
