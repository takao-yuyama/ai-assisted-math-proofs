import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexModels

/-! Separability of the prescribed edge subgroup makes it possible to
realize that subgroup as the exact trace of a finite vertex cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

noncomputable section

variable {G H : Type} [Group G] [Group H]

theorem finite_index_subgroup_with_exact_edge_trace
    (P : FiniteIndexNormalSubgroup G) (f : H→*G) (inj : Function.Injective f)
    (K : Subgroup H) [K.FiniteIndex] (inside : K.map f≤P.toSubgroup)
    (sep : SubsetSeparable (K.map f : Set G)) :
    ∃ D : Subgroup G,D.FiniteIndex ∧ D≤P.toSubgroup ∧ D.comap f=K := by
  classical
  let Q := K.map f
  let I := {a : H⧸K // a.out∉K}
  have blocked (a : I) : f a.val.out∉Q := by
    rintro ⟨h,hh,read⟩
    exact a.property (inj read ▸ hh)
  obtain ⟨N,below,tests⟩ := separate_finite_family P (fun _ : I=>(Q : Set G))
    (fun a=>f a.val.out) (fun a=>sep _ (blocked a))
  let D := saturation Q N
  have smaller : D≤P.toSubgroup := by
    intro g hg
    obtain ⟨h,hh,eq⟩ := saturation_same_class hg
    have good : g⁻¹*h∈P.toSubgroup := below (QuotientGroup.eq.mp eq)
    have prod := P.toSubgroup.mul_mem (inside hh) (P.toSubgroup.inv_mem good)
    rwa [show h*(g⁻¹*h)⁻¹=g by group] at prod
  refine ⟨D,inferInstance,smaller,?_⟩
  ext h
  constructor
  · intro hits
    by_contra missing
    let a : H⧸K := QuotientGroup.mk h
    have rel : a.out⁻¹*h∈K := QuotientGroup.eq.mp (Quotient.out_eq a)
    have rest : a.out∉K := fun ha=>missing (by
      obtain hx := K.mul_mem ha rel
      rwa [mul_inv_cancel_left] at hx)
    let i : I := ⟨a,rest⟩
    have kth : f (a.out⁻¹*h)∈D := subgroup_le_saturation Q N ⟨_,rel,rfl⟩
    have left : f h∈D := hits
    have out := D.mul_mem left (D.inv_mem kth)
    rw [←map_inv,←map_mul,show h*(a.out⁻¹*h)⁻¹=a.out by group] at out
    obtain ⟨x,hx,eq⟩ := saturation_same_class out
    exact (tests i).avoid_matching_product hx eq
  · intro hK
    exact subgroup_le_saturation Q N ⟨h,hK,rfl⟩

theorem special_finite_index_subgroup_with_exact_edge_trace
    (P : FiniteIndexNormalSubgroup G) (model : FiniteSpecialModel P.toSubgroup)
    (f : H→*G) (inj : Function.Injective f)
    (K : Subgroup H) [K.FiniteIndex] (inside : K.map f≤P.toSubgroup)
    (sep : SubsetSeparable (K.map f : Set G)) :
    ∃ D : Subgroup G,D.FiniteIndex ∧ FiniteSpecialModel D ∧ D.comap f=K := by
  obtain ⟨D,index,inc,eq⟩ := finite_index_subgroup_with_exact_edge_trace P f inj K inside sep
  let _ := index
  have special := finite_index_model model (D.subgroupOf P.toSubgroup)
  let e : D≃*(D.subgroupOf P.toSubgroup) := Subgroup.subgroupOfEquivOfLe inc |>.symm
  obtain ⟨L,V,finiteL,finiteV,E,symm,ir,X,o,⟨a⟩⟩ := special
  exact ⟨D,index,⟨L,V,finiteL,finiteV,E,symm,ir,X,o,⟨e.trans a⟩⟩,eq⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.special_finite_index_subgroup_with_exact_edge_trace
