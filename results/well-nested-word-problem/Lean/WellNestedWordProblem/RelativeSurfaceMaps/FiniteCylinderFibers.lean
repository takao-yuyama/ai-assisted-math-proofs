import WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
import WNPlaneCyclicIndex
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Finite.Lattice

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open MulAction
variable {G E D : Type} [Group G] [MulAction G E]

/-- A nontrivial infinite-order stabilizing element suffices for a finite
orbit under an infinite cyclic group. -/
theorem finite_cyclic_orbit [IsCyclic G] (e : E) (x : G)
    (infinite : ¬ IsOfFinOrder x) (fixes : x • e = e) : (orbit G e).Finite := by
  let _ : (Subgroup.zpowers x).FiniteIndex := WNPlane.finite_index_of_infinite_axis x infinite
  have sub : Subgroup.zpowers x ≤ stabilizer G e :=
    Subgroup.zpowers_le.mpr fixes
  let _ := Subgroup.finiteIndex_of_le sub
  let _ : Finite (orbit G e) := Finite.of_equiv _ (orbitEquivQuotientStabilizer G e).symm
  exact Set.toFinite _

variable [MulAction G D]
/-- Finite orbit representatives in the ambient set, together with
finite stabilizer orbits in the fibre, give a finite fibre. -/
theorem finite_fiber (f : E → D) (moves : ∀ (g : G) (e : E), f (g • e) = g • f e)
    (samples : List E) (covers : ∀ e, ∃ v ∈ samples, e ∈ orbit G v) (c : D)
    (finite : let K := stabilizer G c
      let _ := MulAction.compHom E K.subtype
      ∀ e, f e = c → (orbit K e).Finite) :
    {e | f e = c}.Finite := by
  classical
  let K := stabilizer G c
  let _ := MulAction.compHom E K.subtype
  let part (v : E) : Set E := {e | f e = c ∧ e ∈ orbit G v}
  have one (v : E) : (part v).Finite := by
    by_cases live : (part v).Nonempty
    · obtain ⟨x, hx, j, hj⟩ := live
      have each : part v ⊆ orbit K x := by
        rintro y ⟨hy, g, hg⟩
        change j • v = x at hj
        change g • v = y at hg
        have move : (g * j⁻¹) • x = y := by rw [mul_smul, ←hj, inv_smul_smul, hg]
        have keep : (g * j⁻¹) ∈ K := by
          change (g * j⁻¹) • c = c
          calc
            (g * j⁻¹) • c = (g * j⁻¹) • f x := congrArg ((g * j⁻¹) • ·) hx.symm
            _ = f ((g * j⁻¹) • x) := (moves _ _).symm
            _ = c := (congrArg f move).trans hy
        exact ⟨⟨g * j⁻¹, keep⟩, move⟩
      exact (finite x hx).subset each
    · exact (Set.not_nonempty_iff_eq_empty.mp live).symm ▸ Set.finite_empty
  have all := (samples.toFinset.finite_toSet).biUnion (fun v _ => one v)
  apply all.subset
  intro e he
  obtain ⟨v, hv, reach⟩ := covers e
  exact Set.mem_iUnion₂.mpr ⟨v, List.mem_toFinset.mpr hv, he, reach⟩

#print axioms finite_cyclic_orbit
#print axioms finite_fiber
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
