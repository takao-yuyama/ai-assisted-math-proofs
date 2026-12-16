import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionNormalCoreRestrictions

/-! Use a common marking of the boundary group to compare the
normal covers of two different ambient completion models. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise

variable {C G : Type} [Group C] [Group G]

theorem finite_normal_cover_induces_marked_boundary_kernel
    (φ : C→*G) (K B W : Subgroup G) [W.FiniteIndex]
    (given : FiniteIndexNormalSubgroup G)
    (closed : ∀ k∈K, ∀ x∈W, k*x*k⁻¹∈W)
    (other : ∀ g∉(K : Set G)*(φ.range : Set G), ∀ x : C, g*φ x*g⁻¹∈B → g*φ x*g⁻¹∈W)
    (deep : (W.comap φ).normalCore≤(given.toSubgroup⊓B.normalCore).comap φ) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      N.toSubgroup.comap φ=(W.comap φ).normalCore := by
  classical
  let N := given⊓FiniteIndexNormalSubgroup.ofSubgroup W.normalCore
  refine ⟨N,fun _ h => h.1,?_⟩
  ext x
  constructor
  · rintro ⟨_,h⟩ y
    change φ (y*x*y⁻¹)∈W
    rw [map_mul,map_mul,map_inv]
    exact h (φ y)
  · intro h
    have threshold := deep h
    refine ⟨threshold.1,?_⟩
    change ∀ g : G, g*φ x*g⁻¹∈W
    intro g
    by_cases same : g∈(K : Set G)*(φ.range : Set G)
    · obtain ⟨k,hk,p,⟨y,rfl⟩,rfl⟩ := Set.mem_mul.mp same
      have inside := h y
      change φ (y*x*y⁻¹)∈W at inside
      rw [map_mul,map_mul,map_inv] at inside
      rw [show (k*φ y)*φ x*(k*φ y)⁻¹=k*(φ y*φ x*(φ y)⁻¹)*k⁻¹ by group]
      exact closed k hk _ inside
    · exact other g same x (threshold.2 g)

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_normal_cover_induces_marked_boundary_kernel
