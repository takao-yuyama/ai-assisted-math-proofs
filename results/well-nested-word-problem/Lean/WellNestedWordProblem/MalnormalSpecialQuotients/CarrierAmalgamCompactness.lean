import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamCover

/-! The carriers remain cocompact after restricting to a finite
normal cover. The union in the resulting tree of carriers has a
finite bank for the join of the two restricted stabilizers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section
variable {G W I : Type} [Group G] [MulAction G W]

theorem normal_kernel_orbit_bank [Finite I] (P : Subgroup G) (N : FiniteIndexNormalSubgroup G)
    (u : I→W) : ∃ (J : Type) (_ : Finite J) (v : J→W),
    orbitBank (P⊓N.toSubgroup) v=orbitBank P u := by
  let q := QuotientGroup.mk' N.toSubgroup
  let J := I × (P.map q)
  let lift (v : P.map q) : P := ⟨v.property.choose,v.property.choose_spec.1⟩
  let v (a : J) : W := (lift a.2).val • u a.1
  refine ⟨J,inferInstance,v,?_⟩
  ext x
  constructor
  · rintro ⟨⟨i,a⟩,g,rfl⟩
    exact ⟨i,⟨g.val*(lift a).val,P.mul_mem g.property.1 (lift a).property⟩,
      mul_smul g.val (lift a).val (u i)⟩
  · rintro ⟨i,g,rfl⟩
    let a : P.map q := ⟨q g.val,⟨g.val,g.property,rfl⟩⟩
    let h := lift a
    have same : q h.val=q g.val := a.property.choose_spec.2
    have ker : g.val*h.val⁻¹∈N.toSubgroup := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (g.val*h.val⁻¹)=1
      rw [map_mul,map_inv,same,mul_inv_cancel]
    refine ⟨(i,a),⟨g.val*h.val⁻¹,⟨P.mul_mem g.property (P.inv_mem h.property),ker⟩⟩,?_⟩
    change (g.val*h.val⁻¹) • (h.val • u i)=g.val • u i
    rw [mul_smul,inv_smul_smul]

namespace CarrierAmalgam

theorem orbit_bank_of_amalgam_union {J : Type} [Finite I] [Finite J]
    (A B : Set W) (N : Subgroup G) (a : I→W) (b : J→W)
    (ra : orbitBank (MulAction.stabilizer G A⊓N) a=A)
    (rb : orbitBank (MulAction.stabilizer G B⊓N) b=B) :
    let H := carrierJoin A B N
    letI := MulAction.compHom W H.subtype
    ∃ (K : Type) (_ : Finite K) (w : K→W), orbitBank H w =
      ⋃ t : Node (G := H) A B, carrier A B t := by
  let H := carrierJoin A B N
  let _ := MulAction.compHom W H.subtype
  refine ⟨I⊕J,inferInstance,Sum.elim a b,?_⟩
  ext x
  constructor
  · rintro ⟨i,g,rfl⟩
    rcases i with i|i
    · refine Set.mem_iUnion.mpr ⟨left A B g,?_⟩
      exact Set.smul_mem_smul_set (ra ▸ ⟨i,1,one_smul ..⟩)
    · refine Set.mem_iUnion.mpr ⟨right A B g,?_⟩
      exact Set.smul_mem_smul_set (rb ▸ ⟨i,1,one_smul ..⟩)
  · intro found
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp found
    rcases every_node A B t with ⟨g,rfl⟩|⟨g,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := (show x∈g • A from ht)
      obtain ⟨i,h,rfl⟩ := ra.symm ▸ hz
      exact ⟨.inl i,⟨g.val*h.val,H.mul_mem g.property ((show MulAction.stabilizer G A ⊓ N≤H from le_sup_left) h.property)⟩,mul_smul ..⟩
    · obtain ⟨z,hz,rfl⟩ := (show x∈g • B from ht)
      obtain ⟨i,h,rfl⟩ := rb.symm ▸ hz
      exact ⟨.inr i,⟨g.val*h.val,H.mul_mem g.property ((show MulAction.stabilizer G B ⊓ N≤H from le_sup_right) h.property)⟩,mul_smul ..⟩

theorem finite_bank_of_amalgam_union {J : Type} [Finite I] [Finite J]
    (A B : Set W) (N : FiniteIndexNormalSubgroup G) (u : I→W) (v : J→W)
    (readA : orbitBank (MulAction.stabilizer G A) u=A)
    (readB : orbitBank (MulAction.stabilizer G B) v=B) :
    let H := carrierJoin A B N.toSubgroup
    letI := MulAction.compHom W H.subtype
    ∃ (K : Type) (_ : Finite K) (w : K→W), orbitBank H w =
      ⋃ t : Node (G := H) A B, carrier A B t := by
  let H := carrierJoin A B N.toSubgroup
  let _ := MulAction.compHom W H.subtype
  obtain ⟨P,fp,a,as_⟩ := normal_kernel_orbit_bank (MulAction.stabilizer G A) N u
  obtain ⟨Q,fq,b,bs⟩ := normal_kernel_orbit_bank (MulAction.stabilizer G B) N v
  let _ : Finite P := fp
  let _ : Finite Q := fq
  have ra : orbitBank (MulAction.stabilizer G A ⊓ N.toSubgroup) a=A := as_.trans readA
  have rb : orbitBank (MulAction.stabilizer G B ⊓ N.toSubgroup) b=B := bs.trans readB
  exact orbit_bank_of_amalgam_union A B N.toSubgroup a b ra rb

end CarrierAmalgam
end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.normal_kernel_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.finite_bank_of_amalgam_union
