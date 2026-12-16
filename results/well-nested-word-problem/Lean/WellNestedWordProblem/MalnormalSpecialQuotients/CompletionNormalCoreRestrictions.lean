import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
import Mathlib.Tactic.Group

/-! Separate the two inputs to the normal-core computation in
Haglund--Wise, Section 6: the underlying finite completion and
the extra finite quotient read by the canonical retraction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise

variable {G : Type} [Group G]

theorem normal_core_restriction_of_trivial_other_returns
    (P K B W : Subgroup G)
    (underlying : W≤B)
    (closed : ∀ k∈K, ∀ w∈W, k*w*k⁻¹∈W)
    (other : ∀ g∉(K : Set G)*(P : Set G), ∀ x∈P, g*x*g⁻¹∈B → g*x*g⁻¹∈W) :
    W.normalCore.comap P.subtype =
      B.normalCore.comap P.subtype⊓(W.comap P.subtype).normalCore := by
  classical
  ext x
  constructor
  · intro mem
    change (∀ g : G, g*x.val*g⁻¹∈W) at mem
    exact ⟨fun g => underlying (mem g),fun p => mem p.val⟩
  · rintro ⟨under_,intrinsic⟩
    change ∀ g : G, g*x.val*g⁻¹∈W
    intro g
    by_cases same : g∈(K : Set G)*(P : Set G)
    · obtain ⟨k,hk,p,hp,rfl⟩ := Set.mem_mul.mp same
      have ready : p*x.val*p⁻¹∈W := intrinsic ⟨p,hp⟩
      have eq : (k*p)*x.val*(k*p)⁻¹=k*(p*x.val*p⁻¹)*k⁻¹ := by group
      rw [eq]
      exact closed k hk _ ready
    · exact other g same x.val x.property (under_ g)

/-- When the projection kills every elevation of a different
boundary, its induced normal-core restriction comes entirely from
the underlying completion. -/
theorem normal_core_restriction_of_all_returns_trivial
    (P B W : Subgroup G) (underlying : W≤B)
    (other : ∀ g : G, ∀ x∈P, g*x*g⁻¹∈B → g*x*g⁻¹∈W) :
    W.normalCore.comap P.subtype = B.normalCore.comap P.subtype := by
  ext x
  exact ⟨fun h g => underlying (h g),fun h g => other g x.val x.property (h g)⟩

variable {I : Type} [Finite I]

theorem simultaneous_completion_normal_covers (P K B W : I→Subgroup G)
    (given : FiniteIndexNormalSubgroup G) [∀ i, (W i).FiniteIndex]
    (underlying : ∀ i, W i≤B i)
    (closed : ∀ i, ∀ k∈K i, ∀ w∈W i, k*w*k⁻¹∈W i)
    (other : ∀ i j (g : G), ¬(i=j ∧ g∈(K i : Set G)*(P j : Set G)) →
      ∀ x∈P j, g*x*g⁻¹∈B i → g*x*g⁻¹∈W i)
    (ready : ∀ j,
      let H := ((W j).comap (P j).subtype).normalCore
      H≤given.toSubgroup.comap (P j).subtype ∧ ∀ i, H≤(B i).normalCore.comap (P j).subtype) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ j, N.toSubgroup.comap (P j).subtype=((W j).comap (P j).subtype).normalCore := by
  let J : Subgroup G := ⨅ i, (W i).normalCore
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  let _ : J.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  let N := given⊓FiniteIndexNormalSubgroup.ofSubgroup J
  refine ⟨N,fun _ h => h.1,?_⟩
  intro j
  let S := ((W j).comap (P j).subtype).normalCore
  have self : (W j).normalCore.comap (P j).subtype=(B j).normalCore.comap (P j).subtype⊓S :=
    normal_core_restriction_of_trivial_other_returns (P j) (K j) (B j) (W j) (underlying j) (closed j)
      (fun g hg => other j j g (fun h => hg h.2))
  have cross (i : I) (different : i≠j) :
      (W i).normalCore.comap (P j).subtype=(B i).normalCore.comap (P j).subtype :=
    normal_core_restriction_of_all_returns_trivial (P j) (B i) (W i) (underlying i)
      (fun g => other i j g (fun h => different h.1))
  ext x
  constructor
  · rintro ⟨_,hx⟩
    have mem : x∈(W j).normalCore.comap (P j).subtype := Subgroup.mem_iInf.mp hx j
    rw [self] at mem
    exact mem.2
  · intro hx
    refine ⟨(ready j).1 hx,Subgroup.mem_iInf.mpr (fun i => ?_)⟩
    change x∈(W i).normalCore.comap (P j).subtype
    by_cases same : i=j
    · subst i
      rw [self]
      exact ⟨(ready j).2 j hx,hx⟩
    · rw [cross i same]
      exact (ready j).2 i hx

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.simultaneous_completion_normal_covers
