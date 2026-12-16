import WellNestedWordProblem.AnnulusSplitting.TracePoles
import Mathlib.Data.Fintype.Pigeonhole

/-! Two positioned regular traces with trivial common period have
disjoint sets of boundary points tracked by their vertices. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product

attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}

/-- Two cyclic subgroups with trivial intersection have disjoint limit
sets. A ray following both would give infinitely many close pairs of
powers, whereas each relative displacement determines the pair. -/
theorem disjoint_cyclic_limitSets_of_trivial_inter (m : Marking ev) (a b : G)
    (trivial : ∀ i j : ℤ, a^i = b^j → a^i = 1) :
    Disjoint (limitSet m (Subgroup.zpowers a)) (limitSet m (Subgroup.zpowers b)) := by
  classical
  rw [Set.disjoint_left]
  rintro x ⟨P,nearA⟩ ⟨Q,nearB⟩
  let O := wordDistance m
  let r := repr x
  have powers (h : G) (B : ℕ)
      (near : ∀ n, ∃ g ∈ Subgroup.zpowers h, O.d (r.pt n) g ≤ B) :
      ∀ n, ∃ j : ℤ, O.d (r.pt n) (h^j) ≤ B := by
    intro n
    obtain ⟨g,hg,close⟩ := near n
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨j,close⟩
  choose i before using powers a P nearA
  choose j after using powers b Q nearB
  let step (n : ℕ) := (a^i n)⁻¹ * b^j n
  have bounded (n : ℕ) : O.d 1 (step n) ≤ P+Q := by
    have translate : O.d 1 (step n) = O.d (a^i n) (b^j n) := by
      simpa [step] using translated m (a^i n)⁻¹ (a^i n) (b^j n)
    rw [translate]
    exact (O.triangle _ (r.pt n) _).trans (Nat.add_le_add ((O.symm _ _).trans_le (before n)) (after n))
  have product (n : ℕ) : a^i n * step n = b^j n := by simp [step]
  have center {n k : ℕ} (same : step n = step k) : a^i n = a^i k := by
    have equal : a^(i n-i k) = b^(j n-j k) := by
      rw [zpow_sub,zpow_sub]
      calc
        _ = (a^i n * step n) * (a^i k * step n)⁻¹ := by group
        _ = _ := by rw [product n,same,product k]
    apply mul_inv_eq_one.mp
    rw [← zpow_sub]
    exact trivial _ _ equal
  let ball := MullerSchupp.Treewidth.finiteBall m 1 (P+Q)
  let tab (n : ℕ) : {g : G // g ∈ ball} := ⟨step n,MullerSchupp.Treewidth.contains_ball m 1 _ _ (bounded n)⟩
  obtain ⟨w,inf⟩ := Finite.exists_infinite_fiber tab
  have infinite : (tab ⁻¹' {w}).Infinite := infinite_coe_iff.mp inf
  obtain ⟨k,hk⟩ := infinite.nonempty
  apply infinite ((Set.finite_Iic (O.d 1 (a^i k) + P)).subset ?_)
  intro n hn
  have same : step n = step k :=
    congrArg Subtype.val ((Set.mem_singleton_iff.mp hn).trans (Set.mem_singleton_iff.mp hk).symm)
  have eq := center same
  have bound := O.triangle 1 (a^i k) (r.pt n)
  rw [r.rad,O.symm (a^i k) (r.pt n)] at bound
  exact bound.trans (Nat.add_le_add_left (eq ▸ before n) _)

end WellNestedWordProblem.Geometry.RayBoundary

#print axioms WellNestedWordProblem.Geometry.RayBoundary.disjoint_cyclic_limitSets_of_trivial_inter

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTraceLimitSeparation {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)
variable (a b : G) {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}

/-- No boundary ray follows both lifted cuts when their cyclic subgroups
have trivial intersection. -/
theorem disjoint_nearRegularTrace_of_trivial_common_period
    (trivial : ∀ i j : ℤ, a^i = b^j → a^i = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition) :
    Disjoint {x | NearRegularTrace v a p m x} {x | NearRegularTrace v b q m x} := by
  have groupEq : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have trivial' : (letI := Geometry.Electric.Combing.toGroup G; ∀ i j : ℤ, a^i = b^j → a^i = 1) :=
    (congrArg (fun inst : Group G => letI := inst; ∀ i j : ℤ, a^i = b^j → a^i = 1) groupEq).mpr trivial
  have disjoint := disjoint_cyclic_limitSets_of_trivial_inter m a b trivial'
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp disjoint ((nearRegularTrace_iff_mem_cyclicLimitSet v a p m left e x).mp hx)
    ((nearRegularTrace_iff_mem_cyclicLimitSet v b q m right d x).mp hy)

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.disjoint_nearRegularTrace_of_trivial_common_period
