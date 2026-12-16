import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamCompactness

/-! Finite carrier orbit banks are preserved by finite index
restriction and by taking the intersection of two carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section
variable {G W I J : Type} [Group G] [MulAction G W]

theorem finite_index_carrier_orbit_bank [Finite I] (P N : Subgroup G) [N.FiniteIndex] (u : I→W) :
    ∃ (F : Type) (_ : Finite F) (v : F→W), orbitBank (P⊓N) v=orbitBank P u := by
  let N₀ := FiniteIndexNormalSubgroup.ofSubgroup N.normalCore
  obtain ⟨F,finite,v,read⟩ := normal_kernel_orbit_bank P N₀ u
  refine ⟨F,finite,v,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    have inside : v i∈orbitBank P u := read ▸ ⟨i,1,one_smul _ _⟩
    exact orbit_bank_stable P u ⟨g.val,g.property.1⟩ inside
  · intro x hx
    obtain ⟨i,g,move⟩ := read.symm ▸ hx
    exact ⟨i,⟨g.val,g.property.1,N.normalCore_le g.property.2⟩,move⟩

theorem finite_bank_of_two_carrier_intersection [Finite I] [Finite J]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P Q : Subgroup G) (u : I→W) (v : J→W) :
    ∃ (F : Type) (_ : Finite F) (w : F→W),
      orbitBank (P⊓Q) w=orbitBank P u∩orbitBank Q v := by
  classical
  let F := {ij : I×J // ∃ a : P, ∃ b : Q, a.val • u ij.1=b.val • v ij.2}
  have choices (i : F) : ∃ a : P, ∃ b : Q, a.val • u i.val.1=b.val • v i.val.2 :=
    i.property
  choose a b eq using choices
  let w (i : F) := (a i).val • u i.val.1
  refine ⟨F,inferInstance,w,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    have aw : w i∈orbitBank P u := ⟨i.val.1,a i,rfl⟩
    have bw : w i∈orbitBank Q v := ⟨i.val.2,b i,(eq i).symm⟩
    exact ⟨orbit_bank_stable P u ⟨g.val,g.property.1⟩ aw,
      orbit_bank_stable Q v ⟨g.val,g.property.2⟩ bw⟩
  · rintro x ⟨⟨i,p,rp⟩,⟨j,q,rq⟩⟩
    let k : F := ⟨(i,j),p,q,rp.trans rq.symm⟩
    let g := p.val * (a k).val⁻¹
    let h := q.val * (b k).val⁻¹
    have aMove : g • w k=x := by
      change (p.val*(a k).val⁻¹) • ((a k).val • u i)=x
      rw [mul_smul,inv_smul_smul]
      exact rp
    have bMove : h • w k=x := by
      change (q.val*(b k).val⁻¹) • ((a k).val • u k.val.1)=x
      rw [eq k,mul_smul,inv_smul_smul]
      exact rq
    have equal := free (w k) g h (aMove.trans bMove.symm)
    have memP : g∈P := P.mul_mem p.property (P.inv_mem (a k).property)
    have memQ : h∈Q := Q.mul_mem q.property (Q.inv_mem (b k).property)
    exact ⟨k,⟨g,memP,equal.symm ▸ memQ⟩,aMove⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_index_carrier_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_bank_of_two_carrier_intersection
