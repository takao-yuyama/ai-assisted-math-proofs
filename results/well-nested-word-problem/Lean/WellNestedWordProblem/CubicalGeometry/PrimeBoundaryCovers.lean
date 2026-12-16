import WellNestedWordProblem.CubicalGeometry.RegularPeripheralCovers

/-! A finite boundary image can be retained using finite quotients
that detect its prime-order elements. The normal subgroup realizing
all boundary kernels comes from a single quotient of the image group. -/

namespace WellNestedWordProblem.CubicalGeometry.Gluing

variable {A G I : Type} [Group A] [Group G] [Fintype I]

/-- Individual prime-order separation on all finite boundary images
is equivalent to simultaneous extension of their exact kernels by
pullback from the target. -/
theorem prime_separation_iff_exact_boundary_kernels (H : I → Subgroup G) (π : G →* A)
    (finiteImages : ∀ i, Finite ((H i).map π)) :
    (∀ i a, a ∈ (H i).map π → (orderOf a).Prime →
      ∃ M : FiniteIndexNormalSubgroup A, a ∉ M) ↔
      ∃ M : FiniteIndexNormalSubgroup A, ∀ i,
        (M.comap π).toSubgroup.comap (H i).subtype = π.ker.comap (H i).subtype := by
  classical
  constructor
  · intro separate
    let _ (i : I) : Finite ((H i).map π) := finiteImages i
    let P (i : I) := {a : (H i).map π // (orderOf a.val).Prime}
    let B := (i : I) × P i
    let chooseKernel (b : B) : FiniteIndexNormalSubgroup A :=
      (separate b.1 b.2.val.val b.2.val.property b.2.property).choose
    have avoids (b : B) : b.2.val.val ∉ chooseKernel b :=
      (separate b.1 b.2.val.val b.2.val.property b.2.property).choose_spec
    let K := ⨅ b : B, (chooseKernel b).toSubgroup
    let _ : K.FiniteIndex := Subgroup.finiteIndex_iInf (fun b => (chooseKernel b).isFiniteIndex')
    let _ : K.Normal := ⟨fun x hx y => Subgroup.mem_iInf.mpr
      (fun b => (chooseKernel b).isNormal'.conj_mem x (Subgroup.mem_iInf.mp hx b) y)⟩
    refine ⟨FiniteIndexNormalSubgroup.ofSubgroup K,fun i => ?_⟩
    ext h
    change π h.val ∈ K ↔ π h.val = 1
    constructor
    · intro inside
      by_contra live
      let a := π h.val
      have inImage : a ∈ (H i).map π := ⟨h.val,h.property,rfl⟩
      have torsion : IsOfFinOrder a :=
        ((H i).map π).subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨a,inImage⟩)
      obtain ⟨p,prime,divides⟩ :=
        Nat.exists_prime_and_dvd (fun one => live (orderOf_eq_one_iff.mp one))
      let q := a ^ (orderOf a / p)
      have qPrime : (orderOf q).Prime :=
        (orderOf_pow_orderOf_div (orderOf_pos_iff.mpr torsion).ne' divides).symm ▸ prime
      let b : B := ⟨i,⟨⟨q,((H i).map π).pow_mem inImage _⟩,qPrime⟩⟩
      exact avoids b (Subgroup.mem_iInf.mp (K.pow_mem inside _) b)
    · intro one
      rw [one]
      exact K.one_mem
  · rintro ⟨M,exactKernel⟩ i a inImage prime
    obtain ⟨g,hg,rfl⟩ := inImage
    refine ⟨M,fun hit => ?_⟩
    have good : (⟨g,hg⟩ : H i) ∈ (M.comap π).toSubgroup.comap (H i).subtype := hit
    rw [exactKernel i] at good
    change π g = 1 at good
    exact Nat.not_prime_one (by simpa only [good,orderOf_one] using prime)

theorem finite_image_restrictions_of_prime_order (H : I → Subgroup G) (π : G →* A)
    (finiteImages : ∀ i, Finite ((H i).map π))
    (separate : ∀ i a, a ∈ (H i).map π → (orderOf a).Prime →
      ∃ M : FiniteIndexNormalSubgroup A, a ∉ M) :
    ∃ K : FiniteIndexNormalSubgroup G,
      ∀ i, K.toSubgroup.comap (H i).subtype = π.ker.comap (H i).subtype := by
  obtain ⟨M,exactKernel⟩ := (prime_separation_iff_exact_boundary_kernels H π finiteImages).mp separate
  exact ⟨M.comap π,exactKernel⟩

end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.prime_separation_iff_exact_boundary_kernels
#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.finite_image_restrictions_of_prime_order
