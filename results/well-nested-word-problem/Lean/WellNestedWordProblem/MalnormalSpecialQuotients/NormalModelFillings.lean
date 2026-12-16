import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteExtension
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexModels

/-! Passage to a finite-index normal cover for the special models of
peripherally finite fillings. The induced peripheral groups and
compatible filling kernels are those of the existing cover argument. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

/-- A finite special model can be chosen on a finite-index normal subgroup. -/
theorem VirtualFiniteSpecialModel.normal_model {G : Type} [Group G]
    (model : VirtualFiniteSpecialModel G) :
    ∃ N : FiniteIndexNormalSubgroup G, FiniteSpecialModel N.toSubgroup := by
  obtain ⟨H,idx,special⟩ := model
  let _ := idx
  let B := H.normalCore
  let N := FiniteIndexNormalSubgroup.ofSubgroup B
  let R := B.subgroupOf H
  have modelR : FiniteSpecialModel R := finite_index_model special R
  obtain ⟨L,V,finiteL,finiteV,E,symm,irr,X,o,⟨e⟩⟩ := modelR
  let u : B ≃* R := {
    toFun := fun x => ⟨⟨x.val,H.normalCore_le x.property⟩,x.property⟩
    invFun := fun x => ⟨x.val.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  exact ⟨N,L,V,finiteL,finiteV,E,symm,irr,X,o,⟨u.trans e⟩⟩

/-- A special model on a finite-index subgroup of a finite-index subgroup
also supplies a virtual special model on the ambient group. -/
theorem virtual_model_of_finite_index {G : Type} [Group G] (B : Subgroup G) [B.FiniteIndex]
    (model : VirtualFiniteSpecialModel B) : VirtualFiniteSpecialModel G := by
  obtain ⟨D,index,L,V,finiteL,finiteV,E,symm,irr,X,o,⟨e⟩⟩ := model
  let _ := index
  let C := D.map B.subtype
  have finite : C.FiniteIndex := ⟨by
    change (D.map B.subtype).index ≠ 0
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := D))
      (Subgroup.FiniteIndex.index_ne_zero (H := B))⟩
  let f := D.equivMapOfInjective B.subtype B.subtype_injective
  exact ⟨C,finite,L,V,finiteL,finiteV,E,symm,irr,X,o,⟨f.symm.trans e⟩⟩

namespace Cover

variable {G I : Type} [Group G] (B : Subgroup G) [B.Normal] (P : I → Subgroup G)

/-- Deep peripherally finite fillings that preserve a virtual finite
special model. The threshold is chosen before the filling. -/
def FillingModels {A J : Type} [Group A] (D : J → Subgroup A) : Prop :=
  ∃ U : (j : J) → FiniteIndexNormalSubgroup (D j),
    ∀ N : (j : J) → Subgroup (D j), (∀ j,(N j).Normal) → (∀ j,(N j).FiniteIndex) →
      (∀ j,N j ≤ (U j).toSubgroup) →
        VirtualFiniteSpecialModel (A ⧸ Subgroup.normalClosure (raw D N))

private theorem transfer_model [B.FiniteIndex] (R : Set G) (inside : R ⊆ B)
    (model : VirtualFiniteSpecialModel (B ⧸ Subgroup.normalClosure (induced B R))) :
    VirtualFiniteSpecialModel (G ⧸ Subgroup.normalClosure R) := by
  obtain ⟨e⟩ := filled_cover B R inside
  let π := QuotientGroup.mk' (Subgroup.normalClosure R)
  let _ : (B.map π).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective (H := B) (QuotientGroup.mk'_surjective _)
  exact virtual_model_of_finite_index (B.map π) (model_transport e model)

/-- Prove model preservation on one finite-index normal cover and its
actual double-coset peripherals, then transfer to the ambient filling. -/
theorem finite_extension_models [B.FiniteIndex]
    (cover : FillingModels (fun j : Label B P => peripheral B P j.1 j.2.out)) :
    FillingModels P := by
  classical
  obtain ⟨U,good⟩ := cover
  let _ (i : I) : Finite (Classes B P i) := Quotient.finite _
  let V (i : I) (q : Classes B P i) := (U ⟨i,q⟩).toSubgroup
  let _ (i : I) (q : Classes B P i) : (V i q).FiniteIndex := (U ⟨i,q⟩).isFiniteIndex'
  obtain ⟨T,small,restrict⟩ := selected_threshold B P (Classes B P) (fun _ q => q.out) V
  refine ⟨T,?_⟩
  intro N normal finite chosen
  have intoB (i : I) : N i ≤ domain B P i := (chosen i).trans (small i)
  have under : raw P N ⊆ B := by rintro _ ⟨i,n,rfl⟩; exact intoB i n.property
  apply transfer_model B (raw P N) under
  let e := QuotientGroup.quotientMulEquivOfEq (reduced_closure B P N normal intoB)
  apply model_transport e.symm
  let M (j : Label B P) := localKernel B P N j.1 j.2.out
  exact good M (fun j => local_normal B P N normal j.1 j.2.out)
    (fun j => local_finite_index B P N finite j.1 j.2.out)
    (fun j => restrict N chosen j.1 j.2)

end Cover
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.VirtualFiniteSpecialModel.normal_model
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.finite_extension_models
