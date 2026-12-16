import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosets

/-! The double-coset family in a normal cover retains almost
malnormality, including the transporter for equal labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover
variable {G I:Type} [Group G] (B:Subgroup G) [B.Normal] (P:I→Subgroup G)

theorem reduced_almost_malnormal
    (am:∀i j (g:G),Infinite (P i⊓(P j).map (MulAut.conj g).toMonoidHom:Subgroup G)→i=j ∧ g∈P i)
    (a b:Label B P) (r:B)
    (live:Infinite (peripheral B P a.1 a.2.out⊓(peripheral B P b.1 b.2.out).map (MulAut.conj r).toMonoidHom:Subgroup B)) :
    a=b ∧ r∈peripheral B P a.1 a.2.out := by
  obtain ⟨i,c⟩:=a
  obtain ⟨j,d⟩:=b
  let x:=c.out.out
  let y:=d.out.out
  let t:=x*r.val*y⁻¹
  let L:=peripheral B P i c.out⊓(peripheral B P j d.out).map (MulAut.conj r).toMonoidHom
  let D:=P i⊓(P j).map (MulAut.conj t).toMonoidHom
  have first (h:L) : x*h.val.val*x⁻¹∈P i := (mem_peripheral B P i c.out h.val).mp h.property.1
  have next_ (h:L) : x*h.val.val*x⁻¹∈(P j).map (MulAut.conj t).toMonoidHom := by
    obtain ⟨k,mem,eq⟩:=h.property.2
    refine ⟨y*k.val*y⁻¹,(mem_peripheral B P j d.out k).mp mem,?_⟩
    have same:r.val*k.val*r.val⁻¹=h.val.val:=congrArg Subtype.val eq
    change (x*r.val*y⁻¹)*(y*k.val*y⁻¹)*(x*r.val*y⁻¹)⁻¹=x*h.val.val*x⁻¹
    rw [←same]
    group
  let f (h:L) : D:=⟨x*h.val.val*x⁻¹,first h,next_ h⟩
  have big : Infinite D:=Infinite.of_injective f (by
    intro h k eq
    have e:x*h.val.val*x⁻¹=x*k.val.val*x⁻¹:=congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel e))))
  obtain ⟨same,ht⟩:=am i j t big
  subst j
  let p:P i:=⟨t,ht⟩
  have move:p•d.out=c.out:=by
    have acted:p•(QuotientGroup.mk y:G⧸B)=QuotientGroup.mk (t*y):=rfl
    have mul:t*y=x*r.val:=by simp [t,mul_assoc]
    have e:=acted.trans ((congrArg QuotientGroup.mk mul).trans (QuotientGroup.mk_mul_of_mem x r.property))
    simpa only [x,y,QuotientGroup.out_eq'] using e
  have orbits:(Quotient.mk _ c.out:Classes B P i)=Quotient.mk _ d.out:=Quotient.sound ⟨p,move⟩
  have cd:c=d:=(Quotient.out_eq c).symm.trans (orbits.trans (Quotient.out_eq d))
  subst d
  exact ⟨rfl,(mem_peripheral B P i c.out r).mpr ht⟩

#print axioms reduced_almost_malnormal
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

