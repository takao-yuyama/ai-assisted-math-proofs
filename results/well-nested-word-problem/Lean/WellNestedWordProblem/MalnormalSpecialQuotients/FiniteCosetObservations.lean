import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosetWallCollision

/-! Finitely many distinguished double cosets remain distinct
when a subgroup is enlarged by a finite normal kernel. These
are the local separation tests before completing partial
boundary pairings. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G I : Type} [Group G] [Finite I]

theorem finite_coset_observations_preserved (H : Subgroup G) (P : I→Subgroup G)
    (x y : I→G) (given : FiniteIndexNormalSubgroup G)
    (sep : ∀ i,SubsetSeparable (doubleCosetSet (P i) H (x i)))
    (different : ∀ i,y i∉doubleCosetSet (P i) H (x i)) :
    ∃ N : FiniteIndexNormalSubgroup G,N.toSubgroup≤given.toSubgroup ∧
      ∀ i (p : G),p∈P i →
        p • (QuotientGroup.mk (x i) : G⧸saturation H N)≠QuotientGroup.mk (y i) := by
  obtain ⟨N,below,tests⟩ := separate_finite_family given
    (fun i=>doubleCosetSet (P i) H (x i)) y (fun i=>sep i _ (different i))
  refine ⟨N,below,?_⟩
  intro i p hp eq
  have reads : (QuotientGroup.mk (p*x i) : G⧸saturation H N)=QuotientGroup.mk (y i) := eq
  obtain ⟨h,atH,same⟩ := saturation_same_class (QuotientGroup.eq.mp reads)
  let q := QuotientGroup.mk' N.toSubgroup
  have target : q (y i)=q (p*x i*h) := by
    change q ((p*x i)⁻¹*y i)=q h at same
    calc
      q (y i) = q ((p*x i)*((p*x i)⁻¹*y i)) := by rw [mul_inv_cancel_left]
      _ = q (p*x i*h) := by
        rw [map_mul,same]
        simp only [map_mul]
  exact (tests i).avoid_matching_product (mem_doubleCosetSet.mpr ⟨p,hp,h,atH,rfl⟩) target

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_coset_observations_preserved
