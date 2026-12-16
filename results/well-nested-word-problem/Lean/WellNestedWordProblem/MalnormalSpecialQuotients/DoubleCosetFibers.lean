import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosetWallCollision

/-! Restrict a double coset to a fibre of a finite normal
quotient. The fibre decomposes into finitely many double
cosets of the intersections with the quotient kernel. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
variable {G : Type} [Group G]
noncomputable section

abbrev quotientDoubleFiber (A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) :=
  {p : (A.map (QuotientGroup.mk' N.toSubgroup) : Subgroup (G⧸N.toSubgroup)) ×
       (B.map (QuotientGroup.mk' N.toSubgroup) : Subgroup (G⧸N.toSubgroup)) //
    p.1.val*(QuotientGroup.mk' N.toSubgroup) t*p.2.val=c}

private def liftImage (A : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (x : A.map (QuotientGroup.mk' N.toSubgroup)) : A :=
  ⟨x.property.choose,x.property.choose_spec.1⟩

private theorem liftImage_class (A : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (x : A.map (QuotientGroup.mk' N.toSubgroup)) :
    (QuotientGroup.mk' N.toSubgroup) (liftImage A N x).val=x.val := x.property.choose_spec.2

def doubleFiberCenter (A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) (i : quotientDoubleFiber A B N t c) : G :=
  (liftImage A N i.val.1).val*t*(liftImage B N i.val.2).val

/-- A finite-index normal subgroup cuts a double coset into double
cosets of its intersections with the two factor groups. -/
theorem double_coset_fiber_eq (A B : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (t : G) (c : G⧸N.toSubgroup) :
    (doubleCosetSet A B t ∩ {g | (QuotientGroup.mk' N.toSubgroup) g=c}) =
      ⋃ i : quotientDoubleFiber A B N t c,
        doubleCosetSet (A⊓N.toSubgroup) (B⊓N.toSubgroup) (doubleFiberCenter A B N t c i) := by
  classical
  let q := QuotientGroup.mk' N.toSubgroup
  ext g
  constructor
  · rintro ⟨inDouble,inFibre⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCosetSet.mp inDouble
    let qa : A.map q := ⟨q a,⟨a,ha,rfl⟩⟩
    let qb : B.map q := ⟨q b,⟨b,hb,rfl⟩⟩
    have atFibre : qa.val*q t*qb.val=c := by
      change q a*q t*q b=c
      rwa [←map_mul,←map_mul]
    let i : quotientDoubleFiber A B N t c := ⟨(qa,qb),atFibre⟩
    let aR := liftImage A N qa
    let bR := liftImage B N qb
    have leftClass : q aR.val=q a := liftImage_class A N qa
    have rightClass : q bR.val=q b := liftImage_class B N qb
    have aPart : a*aR.val⁻¹∈A⊓N.toSubgroup := by
      refine ⟨A.mul_mem ha (A.inv_mem aR.property),(QuotientGroup.eq_one_iff _).mp ?_⟩
      change q (a*aR.val⁻¹)=1
      rw [map_mul,map_inv,leftClass,mul_inv_cancel]
    have bPart : bR.val⁻¹*b∈B⊓N.toSubgroup := by
      refine ⟨B.mul_mem (B.inv_mem bR.property) hb,(QuotientGroup.eq_one_iff _).mp ?_⟩
      change q (bR.val⁻¹*b)=1
      rw [map_mul,map_inv,rightClass,inv_mul_cancel]
    refine Set.mem_iUnion.mpr ⟨i,mem_doubleCosetSet.mpr ⟨_,aPart,_,bPart,?_⟩⟩
    change (a*aR.val⁻¹)*(aR.val*t*bR.val)*(bR.val⁻¹*b)=a*t*b
    group
  · intro some
    obtain ⟨i,at_i⟩ := Set.mem_iUnion.mp some
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCosetSet.mp at_i
    let aR := liftImage A N i.val.1
    let bR := liftImage B N i.val.2
    refine ⟨mem_doubleCosetSet.mpr ⟨a*aR.val,A.mul_mem ha.1 aR.property,bR.val*b,B.mul_mem bR.property hb.1,?_⟩,?_⟩
    · change a*aR.val*t*(bR.val*b)=a*(aR.val*t*bR.val)*b
      group
    · change q (a*(aR.val*t*bR.val)*b)=c
      have zeroA : q a=1 := (QuotientGroup.eq_one_iff _).mpr ha.2
      have zeroB : q b=1 := (QuotientGroup.eq_one_iff _).mpr hb.2
      have reachA : q aR.val=i.val.1.val := liftImage_class A N i.val.1
      have reachB : q bR.val=i.val.2.val := liftImage_class B N i.val.2
      simp only [map_mul,zeroA,zeroB,one_mul,mul_one,reachA,reachB]
      exact i.property

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.double_coset_fiber_eq
