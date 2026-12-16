import WellNestedWordProblem.MalnormalSpecialQuotients.VertexKernelsFromMarkedReturns
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedVertexIncidenceBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.CommonCoreCoordinate

/-! The ambient returns at each incidence, including the two
incidences at an HNN vertex, give compatible normal kernels
on the orbit representatives. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open scoped Pointwise
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V : Type} [GroupLaw G] [MulAction G V]
variable (u v : V)
local notation "H" => (edgeGroup G u v)
local notation "A" => (fun i : Orbit G V => MulAction.stabilizer G i.out)
local notation "J" => (fun i : Orbit G V => IncidentEnd u v i)

structure CompatibleReturnData where
  trace : Subgroup H
  K : ∀ i : Orbit G V, J i → Subgroup (A i)
  B : ∀ i : Orbit G V, J i → Subgroup (A i)
  W : ∀ i : Orbit G V, J i → Subgroup (A i)
  finite : ∀ i b, (W i b).FiniteIndex
  reads : ∀ i b, (W i b).comap (incidenceAt u v i b)=trace
  closed : ∀ i b k, k∈K i b → ∀ w∈W i b, k*w*k⁻¹∈W i b
  other : ∀ i b c (g : A i), ¬(b=c ∧ g∈(K i b : Set (A i))*(incidenceAt u v i c).range) →
    ∀ x : H, g*incidenceAt u v i c x*g⁻¹∈B i b → g*incidenceAt u v i c x*g⁻¹∈W i b
  deep : ∀ i b c, trace ≤ (B i b).normalCore.comap (incidenceAt u v i c)

theorem compatible_normal_vertex_kernels_from_returns
    (D : CompatibleReturnData u v)
    (given : ∀ i : Orbit G V, FiniteIndexNormalSubgroup (A i))
    (deep : ∀ i b, D.trace ≤ (given i).toSubgroup.comap (incidenceAt u v i b)) :
    ∃ N : ∀ i : Orbit G V, FiniteIndexNormalSubgroup (A i),
      (∀ i, (N i).toSubgroup≤(given i).toSubgroup) ∧
      ∀ h : H, vertexCocycle G h.val u ∈ (N (vertexClass G u)).toSubgroup ↔
        vertexCocycle G h.val v ∈ (N (vertexClass G v)).toSubgroup := by
  have each (i : Orbit G V) : ∃ N : FiniteIndexNormalSubgroup (A i),
      N.toSubgroup ≤ (given i).toSubgroup ∧ ∀ b, N.toSubgroup.comap (incidenceAt u v i b)=D.trace.normalCore := by
    let _ := D.finite i
    exact finite_vertex_kernel_from_marked_returns (incidenceAt u v i) (D.K i) (D.B i) (D.W i)
      (given i) D.trace (D.reads i) (D.closed i) (D.other i) (fun j=>⟨deep i j,fun l=>D.deep i l j⟩)
  choose N smaller atBoundary using each
  refine ⟨N,smaller,fun h=>?_⟩
  have left : vertexCocycle G h.val u=firstOrbitIncidence u v h := by
    apply Subtype.ext
    exact (vertex_cocycle_of_fixed h.property.1).trans
      (by change _ = MulAut.conj (vertexTransport G u)⁻¹ h.val; rw [MulAut.conj_apply,inv_inv])
  have right : vertexCocycle G h.val v=secondOrbitIncidence u v h := by
    apply Subtype.ext
    exact (vertex_cocycle_of_fixed h.property.2).trans
      (by change _ = MulAut.conj (vertexTransport G v)⁻¹ h.val; rw [MulAut.conj_apply,inv_inv])
  rw [left,right]
  change h∈(N (vertexClass G u)).toSubgroup.comap (incidenceAt u v (vertexClass G u) ⟨false,rfl⟩) ↔
    h∈(N (vertexClass G v)).toSubgroup.comap (incidenceAt u v (vertexClass G v) ⟨true,rfl⟩)
  rw [atBoundary,atBoundary]

theorem cofinal_compatibility_from_ambient_returns
    (prepare : ∀ given : ∀ i : Orbit G V, FiniteIndexNormalSubgroup (A i),
      ∃ D : CompatibleReturnData u v, ∀ i b,
        D.trace≤(given i).toSubgroup.comap (incidenceAt u v i b)) :
    CofinalCompatibleVertexKernels (G:=G) u v := by
  intro given
  obtain ⟨D,depth⟩ := prepare given
  exact compatible_normal_vertex_kernels_from_returns u v D given depth

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.cofinal_compatibility_from_ambient_returns
