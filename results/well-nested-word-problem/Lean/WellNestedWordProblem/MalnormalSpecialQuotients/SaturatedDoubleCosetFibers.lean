import WellNestedWordProblem.MalnormalSpecialQuotients.SaturatedDoubleCosetSeparation

/-! Restricting a saturated double coset to a coarse fibre
leaves a finite union of saturated double cosets of the
kernel subgroups, with conjugated middle factors. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section
variable {G : Type} [Group G]

abbrev saturatedDoubleFiber (P A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) :=
  Σ v : P.map (QuotientGroup.mk' N.toSubgroup), quotientDoubleFiber A B N t (v.val⁻¹*c)

private def liftLeftClass (P : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (u : P.map (QuotientGroup.mk' N.toSubgroup)) : P :=
  ⟨u.property.choose,u.property.choose_spec.1⟩

private theorem liftLeftClass_read (P : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (u : P.map (QuotientGroup.mk' N.toSubgroup)) :
    (QuotientGroup.mk' N.toSubgroup) (liftLeftClass P N u).val=u.val := u.property.choose_spec.2

def saturatedFiberMiddle (P A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) (i : saturatedDoubleFiber P A B N t c) : Subgroup G :=
  (A⊓N.toSubgroup).map (MulAut.conj (liftLeftClass P N i.1).val).toMonoidHom

def saturatedFiberCenter (P A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) (i : saturatedDoubleFiber P A B N t c) : G :=
  (liftLeftClass P N i.1).val*doubleFiberCenter A B N t (i.1.val⁻¹*c) i.2

theorem saturated_double_coset_fiber_eq (P A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) :
    saturatedDoubleCoset P A B t∩{g | (QuotientGroup.mk' N.toSubgroup) g=c} =
      ⋃ i : saturatedDoubleFiber P A B N t c,
        saturatedDoubleCoset (P⊓N.toSubgroup) (saturatedFiberMiddle P A B N t c i)
          (B⊓N.toSubgroup) (saturatedFiberCenter P A B N t c i) := by
  let q := QuotientGroup.mk' N.toSubgroup
  ext x
  constructor
  · rintro ⟨hit,inFibre⟩
    obtain ⟨p,hp,y,hy,rfl⟩ := Set.mem_mul.mp hit
    let k : P.map q := ⟨q p,⟨p,hp,rfl⟩⟩
    let p₀ := (liftLeftClass P N k).val
    have readP : q p₀=q p := liftLeftClass_read P N k
    have second : q y=k.val⁻¹*c := by
      change q (p*y)=c at inFibre
      rw [map_mul] at inFibre
      change q y=(q p)⁻¹*c
      rw [←inFibre,inv_mul_cancel_left]
    have condition : y∈doubleCosetSet A B t∩{g | q g=k.val⁻¹*c} := ⟨hy,second⟩
    rw [double_coset_fiber_eq] at condition
    obtain ⟨i,inside⟩ := Set.mem_iUnion.mp condition
    obtain ⟨a,ha,b,hb,read⟩ := mem_doubleCosetSet.mp inside
    let j : saturatedDoubleFiber P A B N t c := ⟨k,i⟩
    have zero : q (p*p₀⁻¹)=1 := by rw [map_mul,map_inv,readP,mul_inv_cancel]
    have smallP : p*p₀⁻¹∈P⊓N.toSubgroup :=
      ⟨P.mul_mem hp (P.inv_mem (liftLeftClass P N k).property),(QuotientGroup.eq_one_iff _).mp zero⟩
    have mid : p₀*a*p₀⁻¹∈saturatedFiberMiddle P A B N t c j := ⟨a,ha,rfl⟩
    refine Set.mem_iUnion.mpr ⟨j,mem_saturatedDoubleCoset.mpr ⟨_,smallP,_,mid,b,hb,?_⟩⟩
    change (p*p₀⁻¹)*(p₀*a*p₀⁻¹*(p₀*doubleFiberCenter A B N t (k.val⁻¹*c) i)*b)=p*y
    rw [←read]
    group
  · intro hit
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hit
    obtain ⟨p,hp,a,⟨a',ha',ra⟩,b,hb,rfl⟩ := mem_saturatedDoubleCoset.mp hi
    let p₀ := (liftLeftClass P N i.1).val
    let s := doubleFiberCenter A B N t (i.1.val⁻¹*c) i.2
    change p₀*a'*p₀⁻¹=a at ra
    have read : p*(a*saturatedFiberCenter P A B N t c i*b)=(p*p₀)*(a'*s*b) := by
      change p*(a*(p₀*s)*b)=(p*p₀)*(a'*s*b)
      rw [←ra]
      group
    rw [read]
    have y : a'*s*b∈doubleCosetSet (A⊓N.toSubgroup) (B⊓N.toSubgroup) s :=
      mem_doubleCosetSet.mpr ⟨a',ha',b,hb,rfl⟩
    have fibre : a'*s*b∈doubleCosetSet A B t∩{g | q g=i.1.val⁻¹*c} := by
      rw [double_coset_fiber_eq]
      exact Set.mem_iUnion.mpr ⟨i.2,y⟩
    refine ⟨Set.mem_mul.mpr ⟨p*p₀,P.mul_mem hp.1 (liftLeftClass P N i.1).property,
      a'*s*b,fibre.1,rfl⟩,?_⟩
    have pNull : q p=1 := (QuotientGroup.eq_one_iff _).mpr hp.2
    change q ((p*p₀)*(a'*s*b))=c
    rw [map_mul q (p*p₀),map_mul q p,pNull,one_mul,liftLeftClass_read P N i.1]
    rw [show q (a'*s*b)=i.1.val⁻¹*c from fibre.2,mul_inv_cancel_left]

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.saturated_double_coset_fiber_eq
