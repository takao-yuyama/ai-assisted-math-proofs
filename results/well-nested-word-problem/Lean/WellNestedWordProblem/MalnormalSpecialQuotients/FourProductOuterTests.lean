import WellNestedWordProblem.MalnormalSpecialQuotients.TripleProductOuterTests
import WellNestedWordProblem.MalnormalSpecialQuotients.TripleProductSeparation

/-! Short outer factors in the four-subgroup product can be
excluded by finitely many translated three-product tests. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup

section
variable {G : Type} [Group G]

theorem conjugate_product_moves_singleton (t : G) (P Q : Subgroup G) :
    ({t} : Set G)*((P : Set G)*(Q : Set G))=
      (((P.map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G)*
        (Q.map (MulAut.conj t).toMonoidHom : Set G))*({t} : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Set.mem_mul.mp hx
    have eq : z=t := Set.mem_singleton_iff.mp hz
    subst z
    obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_mul.mp hw
    refine Set.mem_mul.mpr ⟨(t*p*t⁻¹)*(t*q*t⁻¹),?_,t,Set.mem_singleton t,by group⟩
    exact Set.mem_mul.mpr ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨w,hw,z,hz,rfl⟩ := Set.mem_mul.mp hx
    have eq : z=t := Set.mem_singleton_iff.mp hz
    subst z
    obtain ⟨p,⟨a,ha,ra⟩,q,⟨b,hb,rb⟩,rfl⟩ := Set.mem_mul.mp hw
    refine Set.mem_mul.mpr ⟨t,Set.mem_singleton t,a*b,Set.mem_mul.mpr ⟨a,ha,b,hb,rfl⟩,?_⟩
    change t*a*t⁻¹=p at ra
    change t*b*t⁻¹=q at rb
    rw [←ra,←rb]
    group

theorem conjugate_factor_moves_singleton (t : G) (P : Subgroup G) :
    ({t} : Set G)*(P : Set G)=(P.map (MulAut.conj t).toMonoidHom : Set G)*({t} : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,p,hp,rfl⟩ := Set.mem_mul.mp hx
    have eq : z=t := Set.mem_singleton_iff.mp hz
    subst z
    exact Set.mem_mul.mpr ⟨t*p*t⁻¹,⟨p,hp,rfl⟩,t,Set.mem_singleton t,inv_mul_cancel_right ..⟩
  · intro hx
    obtain ⟨w,⟨p,hp,read⟩,z,hz,rfl⟩ := Set.mem_mul.mp hx
    have eq : z=t := Set.mem_singleton_iff.mp hz
    subst z
    refine Set.mem_mul.mpr ⟨t,Set.mem_singleton t,p,hp,?_⟩
    change t*p*t⁻¹=w at read
    rw [←read,inv_mul_cancel_right]

end

variable {G T : Type} [GroupLaw G] {ev : T→G}

theorem exclude_four_short_outer_factors (m : Marking ev) (H I A B : Subgroup G) (R : ℕ)
    (sepIAB : SubsetSeparable ((I : Set G)*((A : Set G)*(B : Set G))))
    (sepHIA : SubsetSeparable ((H : Set G)*((I : Set G)*(A : Set G))))
    (sepHAB : ∀ i : G, SubsetSeparable ((H : Set G)*(({i} : Set G)*((A : Set G)*(B : Set G)))))
    (sepHIB : ∀ a : G, SubsetSeparable ((H : Set G)*((I : Set G)*(({a} : Set G)*(B : Set G)))))
    (g : G) (outside : g∉(H : Set G)*((I : Set G)*((A : Set G)*(B : Set G)))) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ h∈H, ∀ i∈I, ∀ a∈A, ∀ b∈B, ∀ z∈saturation (A⊓B) N, h*(i*(a*z*b))=g →
      (R < (wordDistance m).d 1 h) ∧ (R < (wordDistance m).d 1 i) ∧
        (R < (wordDistance m).d 1 a) ∧ (R < (wordDistance m).d 1 b) := by
  let l (h : G) := ({h} : Set G)*((I : Set G)*((A : Set G)*(B : Set G)))
  let u (i : G) := (H : Set G)*(({i} : Set G)*((A : Set G)*(B : Set G)))
  let v (a : G) := (H : Set G)*((I : Set G)*(({a} : Set G)*(B : Set G)))
  let r (b : G) := (H : Set G)*((I : Set G)*((A : Set G)*({b} : Set G)))
  have one (h : G) (hh : h∈H) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (l h) g := by
    have sep : SubsetSeparable (l h) := by
      simpa only [l,Set.singleton_one,mul_one] using sepIAB.translate h 1
    exact sep g (fun hg => outside (Set.mul_subset_mul (Set.singleton_subset_iff.mpr hh) le_rfl hg))
  have two (i : G) (hi : i∈I) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (u i) g :=
    sepHAB i g (fun hg => outside (Set.mul_subset_mul le_rfl
      (Set.mul_subset_mul (Set.singleton_subset_iff.mpr hi) le_rfl) hg))
  have three (a : G) (ha : a∈A) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (v a) g :=
    sepHIB a g (fun hg => outside (Set.mul_subset_mul le_rfl (Set.mul_subset_mul le_rfl
      (Set.mul_subset_mul (Set.singleton_subset_iff.mpr ha) le_rfl)) hg))
  have four (b : G) (hb : b∈B) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (r b) g := by
    have sep : SubsetSeparable (r b) := by
      simpa only [r,Set.singleton_one,one_mul,mul_assoc] using sepHIA.translate 1 b
    exact sep g (fun hg => outside (Set.mul_subset_mul le_rfl (Set.mul_subset_mul le_rfl
      (Set.mul_subset_mul le_rfl (Set.singleton_subset_iff.mpr hb))) hg))
  let all := FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G)
  obtain ⟨N₁,_,tests₁⟩ := separate_over_subgroup_ball m H R l g all one
  obtain ⟨N₂,below₂,tests₂⟩ := separate_over_subgroup_ball m I R u g N₁ two
  obtain ⟨N₃,below₃,tests₃⟩ := separate_over_subgroup_ball m A R v g N₂ three
  obtain ⟨N,below,tests₄⟩ := separate_over_subgroup_ball m B R r g N₃ four
  refine ⟨N,?_⟩
  intro h hh i hi a ha b hb z hz read
  obtain ⟨w,hw,phase⟩ := saturation_same_class hz
  let q := QuotientGroup.mk' N.toSubgroup
  have reads : q z=q w := phase
  have compare : q g=q (h*(i*(a*w*b))) := by
    rw [←read]
    simp only [map_mul,reads]
  have expanded : q g=q (h*(i*(a*(w*b)))) := by simpa only [mul_assoc] using compare
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! small
    exact ((tests₁ h hh small).refine (below.trans (below₃.trans below₂))).avoid_matching_product
      (Set.mem_mul.mpr ⟨h,Set.mem_singleton _,_,Set.mul_mem_mul hi
        (Set.mul_mem_mul (A.mul_mem ha hw.1) hb),rfl⟩) compare
  · by_contra! small
    exact ((tests₂ i hi small).refine (below.trans below₃)).avoid_matching_product
      (Set.mul_mem_mul hh (Set.mul_mem_mul (Set.mem_singleton i)
        (Set.mul_mem_mul (A.mul_mem ha hw.1) hb))) compare
  · by_contra! small
    exact ((tests₃ a ha small).refine below).avoid_matching_product
      (Set.mul_mem_mul hh (Set.mul_mem_mul hi (Set.mul_mem_mul (Set.mem_singleton a) (B.mul_mem hw.2 hb))))
      expanded
  · by_contra! small
    exact (tests₄ b hb small).avoid_matching_product
      (Set.mul_mem_mul hh (Set.mul_mem_mul hi (Set.mul_mem_mul (A.mul_mem ha hw.1) (Set.mem_singleton b))))
      compare

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.exclude_four_short_outer_factors
