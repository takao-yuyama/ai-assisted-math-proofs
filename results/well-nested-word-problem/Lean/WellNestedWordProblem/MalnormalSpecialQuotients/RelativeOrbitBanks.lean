import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! A finite orbit bank restricts along a subgroup of finite index
in the group carrying the bank. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G W : Type} [Group G] [MulAction G W]

theorem restrict_orbit_bank_relative (P : Subgroup G) (T : Subgroup P) [T.FiniteIndex]
    {A : Set W} (bank : HasOrbitBank P A) : HasOrbitBank (T.map P.subtype) A := by
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  let v (i : I×(P⧸T)) : W := (i.2.out.val)⁻¹ • u i.1
  refine ⟨I×(P⧸T),inferInstance,v,?_⟩
  rw [←read]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i,q⟩,g,rfl⟩
    obtain ⟨h,_,eq⟩ := g.property
    have eq' : h.val=g.val := eq
    refine ⟨i,h*q.out⁻¹,?_⟩
    change (h.val*q.out.val⁻¹) • u i=g.val • (q.out.val⁻¹ • u i)
    rw [eq',mul_smul]
  · rintro _ ⟨i,g,rfl⟩
    let q : P⧸T := ((g⁻¹ : P) : P⧸T)
    have rep : (q.out : P⧸T)=((g⁻¹ : P) : P⧸T) := Quotient.out_eq q
    have inT : g*q.out∈T := by simpa using T.inv_mem (QuotientGroup.eq.mp rep)
    refine ⟨(i,q),⟨(g*q.out).val,⟨g*q.out,inT,rfl⟩⟩,?_⟩
    change (g.val*q.out.val) • (q.out.val⁻¹ • u i)=g.val • u i
    rw [mul_smul,smul_inv_smul]

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.restrict_orbit_bank_relative
