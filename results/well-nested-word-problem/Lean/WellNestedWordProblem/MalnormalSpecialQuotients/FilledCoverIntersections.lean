import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.StabilizerFullness

/-! When the filling kernel is inside a normal cover, restriction
and passage to the quotient commute on the actual subgroups. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

variable {G A : Type} [Group G] [Group A]
variable (M : Subgroup G) (π : G →* A)

theorem subgroup_image_intersection (kernel : π.ker ≤ M) (H : Subgroup G) :
    (H.subgroupOf M).map (π.subgroupMap M) = (H.map π).subgroupOf (M.map π) := by
  ext a
  constructor
  · rintro ⟨g,h,rfl⟩
    exact ⟨g.val,h,rfl⟩
  · intro ha
    obtain ⟨x,hx,eq⟩ := show a.val ∈ H.map π from ha
    obtain ⟨y,hy,read⟩ := a.property
    have diff : x⁻¹*y ∈ π.ker := by
      change π (x⁻¹*y) = 1
      rw [map_mul,map_inv,eq,read,inv_mul_cancel]
    have mem : x ∈ M := by
      have group_ : y*(x⁻¹*y)⁻¹ = x := by group
      exact group_ ▸ M.mul_mem hy (M.inv_mem (kernel diff))
    exact ⟨⟨x,mem⟩,hx,Subtype.ext eq⟩

variable (L : Subgroup A) [L.Normal]

def coverConjugation (g : A) : L ≃* L where
  toFun x := ⟨g*x.val*g⁻¹,(inferInstance : L.Normal).conj_mem _ x.property g⟩
  invFun x := ⟨g⁻¹*x.val*g,by simpa only [inv_inv] using
    (inferInstance : L.Normal).conj_mem _ x.property g⁻¹⟩
  left_inv x := Subtype.ext (by change g⁻¹*(g*x.val*g⁻¹)*g = x.val; group)
  right_inv x := Subtype.ext (by change g*(g⁻¹*x.val*g)*g⁻¹ = x.val; group)
  map_mul' x y := Subtype.ext (by change g*(x.val*y.val)*g⁻¹ = (g*x.val*g⁻¹)*(g*y.val*g⁻¹); group)

theorem cover_conjugation_coe (g : A) (x : L) :
    (coverConjugation L g x).val = g*x.val*g⁻¹ := rfl

theorem restrict_conjugate (H : Subgroup A) (g : A) :
    (H.map (MulAut.conj g).toMonoidHom).subgroupOf L =
      (H.subgroupOf L).map (coverConjugation L g).toMonoidHom := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,inH,read⟩ := show a.val ∈ H.map (MulAut.conj g).toMonoidHom from ha
    have into : b ∈ L := by
      have eq : g⁻¹*a.val*g = b := by
        change g*b*g⁻¹ = a.val at read
        rw [←read]
        group
      exact eq ▸ (show g⁻¹*a.val*g ∈ L by simpa only [inv_inv] using
        (inferInstance : L.Normal).conj_mem a.val a.property g⁻¹)
    exact ⟨⟨b,into⟩,inH,Subtype.ext read⟩
  · rintro ⟨b,inH,rfl⟩
    exact ⟨b.val,inH,rfl⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

variable {A : Type} [Group A] (P : Subgroup A)

theorem almost_malnormal_under_equiv (e : A ≃* A)
    (apart : ∀ r : A, Infinite (P ⊓ P.map (MulAut.conj r).toMonoidHom : Subgroup A) → r ∈ P)
    (x : A) (large : Infinite (P.map e.toMonoidHom ⊓
      (P.map e.toMonoidHom).map (MulAut.conj x).toMonoidHom : Subgroup A)) :
      x ∈ P.map e.toMonoidHom := by
  let y := e.symm x
  let S := P ⊓ P.map (MulAut.conj y).toMonoidHom
  have hom : e.toMonoidHom.comp (MulAut.conj y).toMonoidHom =
      (MulAut.conj x).toMonoidHom.comp e.toMonoidHom := by
    ext g
    simp only [y,MonoidHom.comp_apply,MulAut.conj_apply,MulEquiv.coe_toMonoidHom,map_mul,map_inv,
      e.apply_symm_apply]
  have eq : S.map e.toMonoidHom = P.map e.toMonoidHom ⊓
      (P.map e.toMonoidHom).map (MulAut.conj x).toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ e.injective,Subgroup.map_map,Subgroup.map_map,hom]
  have big : Infinite (S.map e.toMonoidHom) := (congrArg (fun H : Subgroup A => Infinite H) eq).mpr large
  let f := S.equivMapOfInjective e.toMonoidHom e.injective
  exact ⟨y,apart y (Infinite.of_injective f.symm f.symm.injective),e.apply_symm_apply x⟩

theorem almost_malnormal_in_subgroup (L : Subgroup A)
    (apart : ∀ r : A, Infinite (P ⊓ P.map (MulAut.conj r).toMonoidHom : Subgroup A) → r ∈ P)
    (r : L) (large : Infinite (P.subgroupOf L ⊓
      (P.subgroupOf L).map (MulAut.conj r).toMonoidHom : Subgroup L)) :
      r ∈ P.subgroupOf L := by
  let f (g : (P.subgroupOf L ⊓ (P.subgroupOf L).map (MulAut.conj r).toMonoidHom : Subgroup L)) :
      (P ⊓ P.map (MulAut.conj r.val).toMonoidHom : Subgroup A) :=
    ⟨g.val.val,g.property.1,by
      obtain ⟨x,hx,eq⟩ := g.property.2
      exact ⟨x.val,hx,congrArg Subtype.val eq⟩⟩
  have inj : Function.Injective f := fun x y eq => Subtype.ext (Subtype.ext
    (congrArg (fun v : (P ⊓ P.map (MulAut.conj r.val).toMonoidHom : Subgroup A) => v.val) eq))
  exact apart r.val (Infinite.of_injective f inj)

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.subgroup_image_intersection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.restrict_conjugate
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.almost_malnormal_under_equiv
