import WellNestedWordProblem.MalnormalSpecialQuotients.ActualEdgeWallBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.InducedVertexWallSites
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates
import WellNestedWordProblem.CubicalGeometry.CosetPeripheralGeometry

/-! Use one marking for each vertex orbit. Both ends of an HNN
edge then give incidences in the same marked vertex group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}

def firstOrbitIncidence (u v : V) : edgeGroup G u v→*MulAction.stabilizer G (vertexClass G u).out :=
  ((MulAut.conj (vertexTransport G u)⁻¹).toMonoidHom.comp (edgeGroup G u v).subtype).codRestrict _ (by
    intro x
    have fx : x.val • u=u := x.property.1
    have vu := vertex_transport_smul G u
    rw [MulAction.mem_stabilizer_iff,MonoidHom.comp_apply]
    change (MulAut.conj (vertexTransport G u)⁻¹ x.val) • (vertexClass G u).out = _
    rw [MulAut.conj_apply,inv_inv]
    change ((vertexTransport G u)⁻¹*x.val*vertexTransport G u) • (vertexClass G u).out=(vertexClass G u).out
    calc
      _ = (vertexTransport G u)⁻¹ • u := by rw [mul_smul,mul_smul,vu,fx]
      _ = (vertexClass G u).out := (congrArg ((vertexTransport G u)⁻¹ • ·) vu.symm).trans (inv_smul_smul ..))

def secondOrbitIncidence (u v : V) : edgeGroup G u v→*MulAction.stabilizer G (vertexClass G v).out :=
  ((MulAut.conj (vertexTransport G v)⁻¹).toMonoidHom.comp (edgeGroup G u v).subtype).codRestrict _ (by
    intro x
    have fx : x.val • v=v := x.property.2
    have vv := vertex_transport_smul G v
    rw [MulAction.mem_stabilizer_iff,MonoidHom.comp_apply]
    change (MulAut.conj (vertexTransport G v)⁻¹ x.val) • (vertexClass G v).out = _
    rw [MulAut.conj_apply,inv_inv]
    change ((vertexTransport G v)⁻¹*x.val*vertexTransport G v) • (vertexClass G v).out=(vertexClass G v).out
    calc
      _ = (vertexTransport G v)⁻¹ • v := by rw [mul_smul,mul_smul,vv,fx]
      _ = (vertexClass G v).out := (congrArg ((vertexTransport G v)⁻¹ • ·) vv.symm).trans (inv_smul_smul ..))

theorem first_orbit_incidence_injective (u v : V) :
    Function.Injective (firstOrbitIncidence (G:=G) u v) :=
  fun _ _ h=>Subtype.ext ((MulAut.conj (vertexTransport G u)⁻¹).injective (congrArg Subtype.val h))

theorem second_orbit_incidence_injective (u v : V) :
    Function.Injective (secondOrbitIncidence (G:=G) u v) :=
  fun _ _ h=>Subtype.ext ((MulAut.conj (vertexTransport G v)⁻¹).injective (congrArg Subtype.val h))

theorem first_orbit_incidence_ambient_range (u v : V) :
    ((MulAction.stabilizer G (vertexClass G u).out).subtype.comp (firstOrbitIncidence u v)).range=
      (edgeGroup G u v).map (MulAut.conj (vertexTransport G u)⁻¹).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem second_orbit_incidence_ambient_range (u v : V) :
    ((MulAction.stabilizer G (vertexClass G v).out).subtype.comp (secondOrbitIncidence u v)).range=
      (edgeGroup G u v).map (MulAut.conj (vertexTransport G v)⁻¹).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem vertex_orbits_covered_by_edge_endpoints (tree : X.IsTree) {u v : V} (_edge : X.Adj u v)
    (single : ∀ x y,X.Adj x y→Cross G u v x y) :
    ∀ q : TreeFilling.Orbit G V,q=vertexClass G u ∨ q=vertexClass G v := by
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  by_cases atU : x=u
  · exact .inl (congrArg (vertexClass G) atU)
  obtain ⟨p⟩ := tree.connected x u
  cases p with
  | nil => exact (atU rfl).elim
  | @cons x y z e tail =>
    obtain ⟨g,h|h⟩ := single x y e
    · exact .inl ((congrArg (vertexClass G) h.1).symm.trans (vertex_class_smul G g u))
    · exact .inr ((congrArg (vertexClass G) h.2).symm.trans (vertex_class_smul G g v))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.vertex_orbits_covered_by_edge_endpoints
