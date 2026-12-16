import WellNestedWordProblem.MalnormalSpecialQuotients.FramedVertexPortsOfMarkedBank
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedIncidentPeripherals

/-! Apply the framed chart construction to each marked vertex
orbit of the one-edge splitting. Each incidence reads the
same cooriented walls on the original edge group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {ev : T → G}
variable {m : Marking ev} (mark : ∀ i : Orbit G V, OrbitMarking m i)
variable (u v : V)

local instance instGroupSubtypeMemSubgroupStabilizerOut_wNMSQTMarkedVertexPortBanks (i : Orbit G V) : Group (MulAction.stabilizer G i.out) :=
  @Electric.Combing.toGroup (MulAction.stabilizer G i.out)
    (@WNPlane.projectLaw (MulAction.stabilizer G i.out) (MulAction.stabilizer G i.out).toGroup)

local instance instGroupSubtypeMemSubgroupEdgeGroup_wNMSQTMarkedVertexPortBanks : Group (edgeGroup G u v) :=
  @Electric.Combing.toGroup (edgeGroup G u v)
    (@WNPlane.projectLaw (edgeGroup G u v) (edgeGroup G u v).toGroup)

variable (E : CompatibleProperEdgeWalls (mark (vertexClass G u)).marking
  (mark (vertexClass G v)).marking (firstOrbitIncidence u v) (secondOrbitIncidence u v))

theorem cross_from_common_edge {a b x y : V}
    (left : Cross G u v a b) (right : Cross G u v x y) : Cross G a b x y := by
  obtain ⟨g,⟨ga,gb⟩|⟨ga,gb⟩⟩ := left <;> obtain ⟨h,⟨ha,hb⟩|⟨ha,hb⟩⟩ := right
  · exact ⟨h*g⁻¹,.inl ⟨by rw [←ga,mul_smul,inv_smul_smul,ha],by rw [←gb,mul_smul,inv_smul_smul,hb]⟩⟩
  · exact ⟨h*g⁻¹,.inr ⟨by rw [←ga,mul_smul,inv_smul_smul,ha],by rw [←gb,mul_smul,inv_smul_smul,hb]⟩⟩
  · exact ⟨h*g⁻¹,.inr ⟨by rw [←gb,mul_smul,inv_smul_smul,hb],by rw [←ga,mul_smul,inv_smul_smul,ha]⟩⟩
  · exact ⟨h*g⁻¹,.inl ⟨by rw [←gb,mul_smul,inv_smul_smul,hb],by rw [←ga,mul_smul,inv_smul_smul,ha]⟩⟩

set_option maxHeartbeats 1500000 in
theorem marked_vertex_ports_of_one_edge (i : Orbit G V)
    (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X) (edge : X.Adj u v)
    (one : ∀ x y, X.Adj x y → Cross G u v x y)
    (qc : ∀ x y, X.Adj x y → ∃ R, IsQuasiconvex m (edgeGroup G x y) R)
    (apart : ∀ x y, X.Adj x y → ∀ g : G, Infinite (edgeGroup G x y ⊓
      (edgeGroup G x y).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G x y)
    (model : @VirtualFiniteSpecialModel (MulAction.stabilizer G i.out)
      (Electric.Combing.toGroup (MulAction.stabilizer G i.out))) :
    letI := cosetWallAction E.group
    Nonempty (VertexIncidenceWallCharts (mark i).marking (incidenceAt u v i) E.side) := by
  let _ := cosetWallAction E.group
  obtain ⟨J,fin,B,proper,b,read,nat⟩ := compatible_edge_bank_in_total_vertex_bank mark u v E i model
  let _ : Fintype J := Fintype.ofFinite J
  let I := IncidentEnd (G:=G) u v i
  let _ : Fintype I := Fintype.ofFinite I
  let A := MulAction.stabilizer G i.out
  let law : GroupLaw A := WNPlane.projectLaw A
  let _ := law
  have qc' (z : I) : ∃ Q, IsQuasiconvex (mark i).marking (incidenceAt u v i z).range Q :=
    marked_incident_peripherals_are_quasiconvex u v m mark moves edge qc i z
  have almost' : ∀ a b (g : A), Infinite ((incidenceAt u v i a).range ⊓
      (incidenceAt u v i b).range.map (MulAut.conj g).toMonoidHom : Subgroup A) →
      a = b ∧ g ∈ (incidenceAt u v i a).range :=
    marked_incident_peripherals_are_almost_malnormal u v moves safe edge
      (fun a b x y ab xy => cross_from_common_edge u v (one a b ab) (one x y xy)) apart i
  exact marked_vertex_bank_has_ports (mark i).marking (incidenceAt u v i) E.side B
    (mark i).δ (mark i).hyperbolic model proper (incidence_at_injective u v i) qc' almost'
    b read nat E.nonconstant E.proper

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_vertex_ports_of_one_edge
