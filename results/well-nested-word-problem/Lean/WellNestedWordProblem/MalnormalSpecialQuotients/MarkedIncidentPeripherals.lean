import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedVertexIncidenceBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity

/-! Transport the ends of a single edge orbit to a vertex
representative. In the HNN case the two resulting neighbours
lie in distinct stabilizer orbits by the absence of inversions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G V T : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {ev : T → G}
variable (u v : V)

def incidenceNeighbor (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) : V :=
  (vertexTransport G (chosenEndpoint u v b.val))⁻¹ • chosenEndpoint u v (!b.val)

theorem incidence_transporter_reads (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) :
    vertexTransport G (chosenEndpoint u v b.val) • i.out = chosenEndpoint u v b.val := by
  have h := vertex_transport_smul G (chosenEndpoint u v b.val)
  rwa [b.property] at h

theorem incidence_neighbor_is_adjacent
    (moves : WNPlane.TreeAction.Preserves G X) (edge : X.Adj u v)
    (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) : X.Adj i.out (incidenceNeighbor u v i b) := by
  have oriented : X.Adj (chosenEndpoint u v b.val) (chosenEndpoint u v (!b.val)) := by
    rcases b with ⟨b,_⟩
    cases b
    · exact edge
    · exact edge.symm
  let t := vertexTransport G (chosenEndpoint u v b.val)
  have back : t⁻¹ • chosenEndpoint u v b.val = i.out := by
    rw [←incidence_transporter_reads u v i b, inv_smul_smul]
  have moved := moves t⁻¹ oriented
  rw [back] at moved
  exact moved

theorem incidence_neighbors_have_distinct_orbits
    (safe : WithoutInversions G X) (edge : X.Adj u v) (i : Orbit G V)
    (a b : IncidentEnd (G:=G) u v i) (g : MulAction.stabilizer G i.out)
    (eq : g.val • incidenceNeighbor u v i b = incidenceNeighbor u v i a) : a = b := by
  apply Subtype.ext
  by_contra diff
  have comp : a.val = !b.val := by
    cases a <;> cases b
    rename_i a ha b hb
    cases a <;> cases b <;> simp_all
  let x := chosenEndpoint u v b.val
  let y := chosenEndpoint u v (!b.val)
  let t := vertexTransport G x
  let s := vertexTransport G (chosenEndpoint u v a.val)
  have sx : s • i.out = y := by
    change vertexTransport G (chosenEndpoint u v a.val) • i.out = chosenEndpoint u v (!b.val)
    rw [←comp]
    exact incidence_transporter_reads u v i a
  have tx : t • i.out = x := incidence_transporter_reads u v i b
  have right : chosenEndpoint u v (!a.val) = x := by rw [comp, Bool.not_not]
  let h := s * g.val * t⁻¹
  have crossX : h • x = y := by
    change ((s * g.val) * t⁻¹) • x = y
    rw [mul_smul, mul_smul, ←tx, inv_smul_smul, show g.val • i.out = i.out from g.property, sx]
  have crossY : h • y = x := by
    have read : g.val • (t⁻¹ • y) = s⁻¹ • x := by
      change g.val • (t⁻¹ • y) = s⁻¹ • chosenEndpoint u v (!a.val) at eq
      rwa [right] at eq
    change ((s * g.val) * t⁻¹) • y = x
    rw [mul_smul, mul_smul, read, smul_inv_smul]
  have xy : X.Adj x y := by
    change X.Adj (chosenEndpoint u v b.val) (chosenEndpoint u v (!b.val))
    rcases b with ⟨b,_⟩
    cases b
    · exact edge
    · exact edge.symm
  exact safe h xy crossX crossY

theorem incidence_range_is_neighbor_edge_group
    (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) :
    (incidenceAt u v i b).range = (edgeGroup G i.out (incidenceNeighbor u v i b)).subgroupOf
      (MulAction.stabilizer G i.out) := by
  have ambient : ((MulAction.stabilizer G i.out).subtype.comp (incidenceAt u v i b)).range =
      (edgeGroup G u v).map (MulAut.conj (vertexTransport G (chosenEndpoint u v b.val))⁻¹).toMonoidHom := by
    rcases b with ⟨b,h⟩
    subst i
    cases b
    · exact first_orbit_incidence_ambient_range u v
    · exact second_orbit_incidence_ambient_range u v
  let x := chosenEndpoint u v b.val
  let y := chosenEndpoint u v (!b.val)
  let t := vertexTransport G x
  have range : ((MulAction.stabilizer G i.out).subtype.comp (incidenceAt u v i b)).range =
      edgeGroup G i.out (incidenceNeighbor u v i b) := by
    have eh : edgeGroup G u v = edgeGroup G x y := by
      change edgeGroup G u v = edgeGroup G (chosenEndpoint u v b.val) (chosenEndpoint u v (!b.val))
      rcases b with ⟨b,_⟩
      cases b
      · rfl
      · exact inf_comm ..
    have atI : t⁻¹ • x = i.out := by
      have tx : t • i.out = x := incidence_transporter_reads u v i b
      rw [←tx, inv_smul_smul]
    rw [ambient, eh, ←edge_group_translate, show (vertexTransport G (chosenEndpoint u v b.val))⁻¹ • x=i.out from atI]
    rfl
  ext h
  change h ∈ (incidenceAt u v i b).range ↔ h.val ∈ edgeGroup G i.out (incidenceNeighbor u v i b)
  rw [←range]
  exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩, fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

theorem incidence_at_injective (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) :
    Function.Injective (incidenceAt u v i b) := by
  rcases b with ⟨b,h⟩
  subst i
  cases b
  · exact first_orbit_incidence_injective u v
  · exact second_orbit_incidence_injective u v

theorem marked_incident_peripherals_are_quasiconvex
    (m : Marking ev) (mark : ∀ i : Orbit G V, OrbitMarking m i)
    (moves : WNPlane.TreeAction.Preserves G X) (edge : X.Adj u v)
    (qc : ∀ a b, X.Adj a b → ∃ Q, IsQuasiconvex m (edgeGroup G a b) Q)
    (i : Orbit G V) (b : IncidentEnd (G:=G) u v i) :
    ∃ Q, SetConvex (wordDistance (mark i).marking) (incidenceAt u v i b).range Q := by
  apply ((mark i).quasiconvex_transfer _).mpr
  rw [incidence_range_is_neighbor_edge_group u v i b]
  have eq : (MulAction.stabilizer G i.out).subtype ''
      ((edgeGroup G i.out (incidenceNeighbor u v i b)).subgroupOf (MulAction.stabilizer G i.out) :
        Set (MulAction.stabilizer G i.out)) = (edgeGroup G i.out (incidenceNeighbor u v i b) : Set G) := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact hh
    · intro hg
      exact ⟨⟨g,hg.1⟩,hg,rfl⟩
  rw [eq]
  exact qc _ _ (incidence_neighbor_is_adjacent u v moves edge i b)

theorem marked_incident_peripherals_are_almost_malnormal
    (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X) (edge : X.Adj u v)
    (one : ∀ u v x y, X.Adj u v → X.Adj x y → Cross G u v x y)
    (apart : ∀ u v, X.Adj u v → ∀ g : G, Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G u v)
    (i : Orbit G V) :
    let P := fun b : IncidentEnd (G:=G) u v i => (incidenceAt u v i b).range
    ∀ a b (g : MulAction.stabilizer G i.out),
      Infinite (P a ⊓ (P b).map (MulAut.conj g).toMonoidHom : Subgroup _) → a = b ∧ g ∈ P a := by
  dsimp only
  intro a b g big
  rw [incidence_range_is_neighbor_edge_group u v i a, incidence_range_is_neighbor_edge_group u v i b] at big
  rw [incidence_range_is_neighbor_edge_group u v i a]
  exact single_edge_orbit_incident_family moves one apart i.out (incidenceNeighbor u v i)
    (incidence_neighbor_is_adjacent u v moves edge i)
    (incidence_neighbors_have_distinct_orbits u v safe edge i) a b g big

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_incident_peripherals_are_quasiconvex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_incident_peripherals_are_almost_malnormal
