import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedSubfamilyIntersections

/-! The convex-carrier product separation property is unchanged
by a group equivalence used to mark the deck action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {G H W : Type} [Group G] [Group H]

theorem subset_separable_of_separable_preimage (e : G≃*H) (S : Set H)
    (h : SubsetSeparable (e ⁻¹' S)) : SubsetSeparable S := by
  intro g missing
  obtain ⟨N,avoid⟩ := h (e.symm g) (by simpa only [Set.mem_preimage,e.apply_symm_apply] using missing)
  let Q := N.toSubgroup.comap e.symm.toMonoidHom
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup Q,?_⟩
  intro x hx member
  have belongs : e.symm (g⁻¹*x)∈N.toSubgroup := member
  apply avoid (e.symm x) (by simpa only [Set.mem_preimage,e.apply_symm_apply] using hx)
  simpa only [map_mul,map_inv] using belongs

theorem product_of_subgroup_comaps_under_equiv (e : G≃*H) (P Q : Subgroup H) :
    ((P.comap e.toMonoidHom : Subgroup G) : Set G)*
      ((Q.comap e.toMonoidHom : Subgroup G) : Set G)=e ⁻¹' ((P : Set H)*(Q : Set H)) := by
  ext x
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_mul.mp h
    exact Set.mem_mul.mpr ⟨e p,hp,e q,hq,(map_mul e _ _).symm⟩
  · intro h
    obtain ⟨p,hp,q,hq,read⟩ := Set.mem_mul.mp h
    have pair : e.symm p*e.symm q=x := by
      rw [←map_mul,read,e.symm_apply_apply]
    have mp : e (e.symm p)∈P := by rwa [e.apply_symm_apply]
    have mq : e (e.symm q)∈Q := by rwa [e.apply_symm_apply]
    exact Set.mem_mul.mpr ⟨e.symm p,mp,e.symm q,mq,pair⟩

variable [MulAction H W]

theorem orbit_bank_of_equiv_preimage {I : Type} (e : G≃*H) (P : Subgroup H) (u : I→W) :
    letI := MulAction.compHom W e.toMonoidHom
    orbitBank (P.comap e.toMonoidHom) u=orbitBank P u := by
  let _ := MulAction.compHom W e.toMonoidHom
  apply Set.Subset.antisymm
  · rintro _ ⟨i,g,rfl⟩
    exact ⟨i,⟨e g.val,g.property⟩,rfl⟩
  · rintro _ ⟨i,h,rfl⟩
    have member : e (e.symm h.val)∈P := by
      rw [e.apply_symm_apply]
      exact h.property
    exact ⟨i,⟨e.symm h.val,member⟩,congrArg (· • u i) (e.apply_symm_apply h.val)⟩

theorem convex_carrier_separation_of_marked_action (D : Distance W) (e : G≃*H)
    (h : letI := MulAction.compHom W e.toMonoidHom
      ConvexCarrierProductSeparable (G := G) D) : ConvexCarrierProductSeparable (G := H) D := by
  let _ := MulAction.compHom W e.toMonoidHom
  intro A B P Q a b cvA cvB bankA bankB
  obtain ⟨I,finiteI,u,readA⟩ := bankA
  obtain ⟨J,finiteJ,v,readB⟩ := bankB
  have sep := h A B (P.comap e.toMonoidHom) (Q.comap e.toMonoidHom) a b cvA cvB
    ⟨I,finiteI,u,(orbit_bank_of_equiv_preimage e P u).trans readA⟩
    ⟨J,finiteJ,v,(orbit_bank_of_equiv_preimage e Q v).trans readB⟩
  apply subset_separable_of_separable_preimage e
  rwa [product_of_subgroup_comaps_under_equiv] at sep

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.convex_carrier_separation_of_marked_action
