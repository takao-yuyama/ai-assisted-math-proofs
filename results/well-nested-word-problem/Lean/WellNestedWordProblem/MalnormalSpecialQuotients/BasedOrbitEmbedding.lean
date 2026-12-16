import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover

/-! Separating matching pairs gives finite covers retaining the
full embedding of a convex carrier or its fixed thickening. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (vertex)
open scoped Pointwise
noncomputable section
variable {G W I : Type} [Group G] [MulAction G W]

theorem quotient_kernel_le_saturation (P : Subgroup G) (N : FiniteIndexNormalSubgroup G) :
    N.toSubgroup≤saturation P N := by
  intro k hk
  refine ⟨1,P.one_mem,?_⟩
  exact (map_one _).trans ((QuotientGroup.eq_one_iff k).mpr hk).symm

/-- For a finite orbit bank, a sufficiently small normal cover has
no unwanted identifications inside the bank modulo its own group. -/
theorem finite_cover_for_embedded_orbit_bank [Finite I]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : Subgroup G) (u : I→W)
    (sep : SubsetSeparable ((P : Set G)*(P : Set G)))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ k∈saturation P N, ∀ x∈orbitBank P u, ∀ y∈orbitBank P u, k • y=x → k∈P := by
  obtain ⟨N,below,factored⟩ := finite_cover_for_based_translates free P P u u sep given
  refine ⟨N,below,?_⟩
  intro k hk x hx y hy eq
  obtain ⟨p,q,rfl⟩ := factored k hk x hx y hy eq
  exact P.mul_mem p.property q.property

/-- The embedding property also holds for every translate of the
whole bank and in every further finite normal cover. -/
theorem normal_cover_for_embedded_translates [Finite I]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : Subgroup G) (u : I→W)
    (sep : SubsetSeparable ((P : Set G)*(P : Set G)))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ K : FiniteIndexNormalSubgroup G, K.toSubgroup≤N.toSubgroup →
        ∀ (g k : G), k∈K.toSubgroup → ∀ x∈orbitBank P u, ∀ y∈orbitBank P u,
          k • (g • y)=g • x → g⁻¹*k*g∈P := by
  obtain ⟨N,below,find⟩ := finite_cover_for_embedded_orbit_bank free P u sep given
  refine ⟨N,below,?_⟩
  intro K inc g k hk x hx y hy eq
  have normal : g⁻¹*k*g∈K.toSubgroup := by
    simpa using K.isNormal'.conj_mem k hk g⁻¹
  have moves : (g⁻¹*k*g) • y=x := by
    rw [mul_smul,mul_smul,eq,inv_smul_smul]
  exact find _ (quotient_kernel_le_saturation P N (inc normal)) x hx y hy moves

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.normal_cover_for_embedded_translates
