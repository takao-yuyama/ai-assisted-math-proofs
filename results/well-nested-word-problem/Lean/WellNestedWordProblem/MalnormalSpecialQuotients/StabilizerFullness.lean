import WellNestedWordProblem.MalnormalSpecialQuotients.FullyElliptic

/-! Conjugate peripheral groups are encoded as stabilizers of
translated peripheral labels. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

variable {G S : Type} [Group G] [MulAction G S]

theorem full_of_stabilizer_intersections (H : Subgroup G)
    (contains : ∀ s : S, Infinite (MulAction.stabilizer G s ⊓ H : Subgroup G) →
      MulAction.stabilizer G s ≤ H) :
    Full (MulAction.stabilizer G : S → Subgroup G) H := by
  intro s x live
  let c := x • s
  have transport : ∀ g ∈ MulAction.stabilizer G s ⊓ H.map (MulAut.conj x⁻¹).toMonoidHom,
      x*g*x⁻¹ ∈ MulAction.stabilizer G c ⊓ H := by
    intro g hg
    constructor
    · have fix : g • s = s := hg.1
      change (x*g*x⁻¹) • (x • s) = x • s
      rw [mul_smul,mul_smul,inv_smul_smul,fix]
    · obtain ⟨h,hh,read⟩ := hg.2
      have eq : x*g*x⁻¹ = h := by
        change (MulAut.conj x⁻¹) h = g at read
        rw [←read,MulAut.conj_apply,inv_inv]
        group
      exact eq.symm ▸ hh
  let lift : (MulAction.stabilizer G s ⊓ H.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
      (MulAction.stabilizer G c ⊓ H : Subgroup G) := fun g => ⟨x*g.val*x⁻¹,transport _ g.property⟩
  have injective : Function.Injective lift := by
    intro g h same
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val same)))
  have large := Infinite.of_injective lift injective
  intro g
  apply contains c large
  have fix : g.val • s = s := g.property
  change (x*g.val*x⁻¹) • (x • s) = x • s
  rw [mul_smul,mul_smul,inv_smul_smul,fix]

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.full_of_stabilizer_intersections
