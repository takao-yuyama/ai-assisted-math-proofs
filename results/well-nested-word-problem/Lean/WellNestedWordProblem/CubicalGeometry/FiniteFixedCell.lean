import WellNestedWordProblem.CubicalGeometry.TiedWalls
import Mathlib.GroupTheory.OrderOfElement

/-! Every finite subgroup of the actual orientation action preserves an
explicit cube in the principal component. For odd order the majority
alone fixes a vertex. No metric realization of the cubical complex is
needed. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open Classical
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem preserved (F:Subgroup G) [Fintype F] (disc:Discrete seeds) (h:F) :
    (orbitRank F disc).cell.image (translateChoice h.val)=(orbitRank F disc).cell := by
  classical
  let r := orbitRank F disc
  have transport (g:F) (v:Orientation seeds) (mem:v∈r.cell) : translateChoice g.val v∈r.cell := by
    apply (r.mem_cell _).mpr
    intro U wall pos
    change shifted g.val⁻¹ U∈v.chosen
    apply (r.mem_cell _).mp mem _ (shift_orbit seeds _ wall)
    have eq := rank_shift F disc g⁻¹ U
    exact eq ▸ pos
  apply Finset.Subset.antisymm
  · intro v hv; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv; exact transport h u hu
  · intro v hv
    refine Finset.mem_image.mpr ⟨translateChoice h.val⁻¹ v,transport h⁻¹ v hv,?_⟩
    rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]

theorem finite_fixed_cell (F:Subgroup G) [Finite F] (disc:Discrete seeds) :
    ∃c:Finset (Orientation seeds),IsDualCube c ∧
      (∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v) ∧
      ∀g∈F,c.image (translateChoice g)=c := by
  classical
  let _ := Fintype.ofFinite F
  let r := orbitRank F disc
  exact ⟨r.cell,r.cube,r.in_component,fun g hg=>preserved F disc ⟨g,hg⟩⟩

theorem torsion_fixed_cell (g:G) (tor:IsOfFinOrder g) (disc:Discrete seeds) :
    ∃c:Finset (Orientation seeds),IsDualCube c ∧
      (∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v) ∧ c.image (translateChoice g)=c := by
  let _ : Finite (Subgroup.zpowers g) := tor.finite_zpowers
  obtain ⟨c,yes,on,hold⟩ := finite_fixed_cell (Subgroup.zpowers g) disc
  exact ⟨c,yes,on,hold g (Subgroup.mem_zpowers _)⟩

#print axioms finite_fixed_cell
#print axioms torsion_fixed_cell
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
