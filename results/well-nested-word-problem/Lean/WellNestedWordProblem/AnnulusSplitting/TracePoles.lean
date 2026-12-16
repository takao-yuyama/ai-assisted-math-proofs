import WellNestedWordProblem.AnnulusSplitting.FrontierPowers
import WNGeometryQuasiconvexLimitSet
import WNGeometryAxisQuasiconvex

/-! Rays that follow the active vertices of a cyclically periodic trace
give exactly the limit set of its cyclic subgroup. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore

attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}

theorem limitSet_zpowers_eq_of_signed_shadows (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (a : G)
    (live : Function.Injective (fun z : ℤ => a^z))
    {positive negative : Boundary (wordDistance m) (1 : G)}
    (along : Shadows m (repr positive) (fun n => a^n))
    (against : Shadows m (repr negative) (fun n => a⁻¹^n)) :
    limitSet m (Subgroup.zpowers a) = {positive,negative} := by
  classical
  let O := wordDistance m
  let H := Subgroup.zpowers a
  have rev : Function.Injective (fun z : ℤ => a⁻¹^z) := by
    intro i j equal
    exact live (by simpa using equal)
  obtain ⟨Q,convex⟩ := cyclic_quasiconvex m C hyp live along against
  have pos : positive ∈ limitSet m H :=
    pole_in_limit m C hyp H Q convex (Subgroup.mem_zpowers a) live along
  have neg : negative ∈ limitSet m H :=
    pole_in_limit m C hyp H Q convex (H.inv_mem (Subgroup.mem_zpowers a)) rev against
  have identify {c : G} (inf : Function.Injective (fun z : ℤ => c^z))
      {p q : Boundary O (1 : G)}
      (first : Shadows m (repr p) (fun n => c^n)) (second : Shadows m (repr q) (fun n => c^n)) :
      p = q := by
    have inj : Function.Injective (fun n : ℕ => c^n) := by
      intro i j equal
      exact_mod_cast (inf (by simpa using equal) : (i : ℤ) = j)
    have same := shadow_unique m C hyp _ inj first second
    exact (point_repr p).symm.trans ((Quotient.sound (s := equivalence O 1) same).trans (point_repr q))
  ext x
  constructor
  · rintro ⟨B,tracks⟩
    have near (n : ℕ) : ∃ j : ℤ, O.d ((repr x).pt n) (1 * a^j) ≤ B := by
      obtain ⟨g,hg,h⟩ := tracks n
      obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact ⟨j,by simpa using h⟩
    choose j close using near
    obtain ⟨sign,shadow⟩ := near_one_axis m (repr x) 1 a live j B close
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    cases sign
    · have powers : axis 1 a false = fun n : ℕ => a^n := by
        funext n
        simp [axis]
      rw [powers] at shadow
      exact Or.inl (identify live shadow along)
    · have powers : axis 1 a true = fun n : ℕ => a⁻¹^n := by
        funext n
        simp [axis,zpow_neg,inv_pow]
      rw [powers] at shadow
      exact Or.inr (identify rev shadow against)
  · intro hx
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact pos
    · exact neg

end WellNestedWordProblem.Geometry.RayBoundary

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTracePoles {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)
variable {S : Set (V × Geometry.Schreier.Vertex a)} (p : RegularCutEdge v a S → EdgePosition)

/-- Compare powers in the word metric's group instance with the ordinary
group operations used to define the cover. -/
theorem mem_zpowers_iff_project (x : G) :
    (letI := Geometry.Electric.Combing.toGroup G; x ∈ Subgroup.zpowers a) ↔ ∃ j : ℤ, a^j = x := by
  have groupEq : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have memEq := congrArg (fun inst : Group G => letI := inst; x ∈ Subgroup.zpowers a) groupEq
  exact memEq.to_iff.trans Subgroup.mem_zpowers_iff

/-- A ray follows a regular trace when every vertex of the ray stays
within a uniform word distance of an active vertex of the trace. -/
def NearRegularTrace (m : Marking ev) (x : Boundary (Geometry.wordDistance m) (1 : G)) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, ∃ z ∈ cutGeodesicTrace v 1 p, ∃ u : V × Geometry.Schreier.Vertex (1 : G),
    activeVertex v 1 z u ∧ (Geometry.wordDistance m).d ((repr x).pt n) u.2.out ≤ B

theorem nearRegularTrace_iff_mem_cyclicLimitSet (m : Marking ev)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (x : Boundary (Geometry.wordDistance m) (1 : G)) :
    NearRegularTrace v a p m x ↔ x ∈ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) := by
  let O := Geometry.wordDistance m
  obtain ⟨R,toPower,toTrace⟩ := active_vertices_regular_trace_near_powers v a m cut e p
  constructor
  · rintro ⟨B,near⟩
    refine ⟨B+R,fun n => ?_⟩
    obtain ⟨z,hz,u,active,close⟩ := near n
    obtain ⟨j,estimate⟩ := toPower z hz u active
    refine ⟨a^j,(mem_zpowers_iff_project a _).mpr ⟨j,rfl⟩,?_⟩
    exact (O.triangle _ u.2.out _).trans (Nat.add_le_add close ((O.symm _ _).trans_le estimate))
  · rintro ⟨B,near⟩
    refine ⟨B+R,fun n => ?_⟩
    obtain ⟨g,hg,close⟩ := near n
    obtain ⟨j,rfl⟩ := (mem_zpowers_iff_project a g).mp hg
    obtain ⟨z,hz,u,active,estimate⟩ := toTrace j
    exact ⟨z,hz,u,active,(O.triangle _ (a^j) _).trans (Nat.add_le_add close estimate)⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.Geometry.RayBoundary.limitSet_zpowers_eq_of_signed_shadows
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.nearRegularTrace_iff_mem_cyclicLimitSet
