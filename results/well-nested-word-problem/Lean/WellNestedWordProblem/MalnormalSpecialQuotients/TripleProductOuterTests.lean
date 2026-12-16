import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleProductSeparation

/-! Finite quotient tests exclude short outer factors in the
three-subgroup product while refinements vary in the saturation
of the intersection of the final two subgroups. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G}

theorem SubsetSeparable.translate {S : Set G} (sep : SubsetSeparable S) (a b : G) :
    SubsetSeparable (({a} : Set G)*S*({b} : Set G)) := by
  intro g outside
  have miss : a⁻¹*g*b⁻¹∉S := by
    intro inside
    exact outside (Set.mem_mul.mpr ⟨a*(a⁻¹*g*b⁻¹),
      Set.mem_mul.mpr ⟨a,Set.mem_singleton _,_,inside,rfl⟩,b,Set.mem_singleton _,by group⟩)
  obtain ⟨N,away⟩ := sep _ miss
  exact ⟨N,separate_translate_at a b g away⟩

theorem middle_translate_of_double_product_separable (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (qsep : QuasiconvexSubgroupSeparability m)
    (H B : Subgroup G) {U Q : ℕ} (qH : IsQuasiconvex m H U) (qB : IsQuasiconvex m B Q) (x : G) :
    SubsetSeparable ((H : Set G)*(({x} : Set G)*(B : Set G))) := by
  let J := B.map (MulAut.conj x).toMonoidHom
  have qc := conjugate_subgroup m C hyp B qB x
  have sep := double_product_separable m C hyp qsep H J qH qc
  have left : (({1} : Set G)*((H : Set G)*(J : Set G))*({x} : Set G)) =
      ((H : Set G)*(({x} : Set G)*(B : Set G))) := by
    simp only [Set.singleton_one,one_mul]
    ext g
    constructor
    · rintro hg
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hg
      have vEq : v=x := Set.mem_singleton_iff.mp hv
      subst v
      obtain ⟨h,hh,j,hj,rfl⟩ := Set.mem_mul.mp hu
      obtain ⟨b,hb,read⟩ := hj
      change x*b*x⁻¹=j at read
      exact Set.mem_mul.mpr ⟨h,hh,x*b,Set.mem_mul.mpr ⟨x,Set.mem_singleton _,b,hb,rfl⟩,
        by rw [←read]; group⟩
    · rintro hg
      obtain ⟨h,hh,u,hu,rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨y,hy,b,hb,rfl⟩ := Set.mem_mul.mp hu
      have same : y=x := Set.mem_singleton_iff.mp hy
      subst y
      have inside : x*b*x⁻¹∈J := ⟨b,hb,rfl⟩
      exact Set.mem_mul.mpr ⟨h*(x*b*x⁻¹),Set.mem_mul.mpr ⟨h,hh,_,inside,rfl⟩,
        x,Set.mem_singleton _,by group⟩
  rw [←left]
  exact sep.translate 1 x

theorem separate_over_subgroup_ball (m : Marking ev) (D : Subgroup G) (R : ℕ)
    (target : G → Set G) (g : G) (given : FiniteIndexNormalSubgroup G)
    (each : ∀ x∈D, ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (target x) g) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ x∈D, (wordDistance m).d 1 x ≤ R → SeparateIn N (target x) g := by
  classical
  let ball := (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset.filter fun x => x∈D
  let pull (x : ball) := target x.val
  have local_ (x : ball) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (pull x) g :=
    each x.val (Finset.mem_filter.mp x.property).2
  obtain ⟨N,inc,all⟩ := separate_finite_family given pull (fun _ => g) local_
  refine ⟨N,inc,?_⟩
  intro x hx length
  exact all ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    (MullerSchupp.Treewidth.contains_ball m 1 x R length),hx⟩⟩

/-- For a point outside three subgroup factors, all the tests in a
fixed-radius word ball can be excluded in one finite quotient. -/
theorem exclude_short_outer_factors (m : Marking ev) (H A B : Subgroup G) (R : ℕ)
    (sepHA : SubsetSeparable ((H : Set G)*(A : Set G)))
    (sepAB : SubsetSeparable ((A : Set G)*(B : Set G)))
    (sepHB : ∀ a : G, SubsetSeparable ((H : Set G)*(({a} : Set G)*(B : Set G))))
    (g : G) (outside : g∉(H : Set G)*((A : Set G)*(B : Set G))) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ h∈H, ∀ a∈A, ∀ b∈B, ∀ z∈saturation (A⊓B) N, h*(a*z*b)=g →
      (R < (wordDistance m).d 1 h) ∧ (R < (wordDistance m).d 1 a) ∧ (R < (wordDistance m).d 1 b) := by
  let l (x : G) := ({x} : Set G)*((A : Set G)*(B : Set G))
  let c (x : G) := (H : Set G)*(({x} : Set G)*(B : Set G))
  let r (x : G) := ((H : Set G)*(A : Set G))*({x} : Set G)
  have left (x : G) (hx : x∈H) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (l x) g := by
    have sep : SubsetSeparable (l x) := by
      simpa only [l,Set.singleton_one,mul_one] using sepAB.translate x 1
    apply sep g
    intro bad
    obtain ⟨y,hy,w,hw,eq⟩ := Set.mem_mul.mp bad
    exact outside (Set.mem_mul.mpr ⟨y,(Set.mem_singleton_iff.mp hy).symm ▸ hx,w,hw,eq⟩)
  have center (x : G) (hx : x∈A) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (c x) g := by
    apply sepHB x g
    intro bad
    obtain ⟨h,hh,u,hu,eq⟩ := Set.mem_mul.mp bad
    obtain ⟨y,hy,b,hb,encode⟩ := Set.mem_mul.mp hu
    exact outside (Set.mem_mul.mpr ⟨h,hh,u,Set.mem_mul.mpr
      ⟨y,(Set.mem_singleton_iff.mp hy).symm ▸ hx,b,hb,encode⟩,eq⟩)
  have right (x : G) (hx : x∈B) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (r x) g := by
    have sep : SubsetSeparable (r x) := by
      simpa only [r,Set.singleton_one,one_mul] using sepHA.translate 1 x
    apply sep g
    intro bad
    obtain ⟨u,hu,y,hy,eq⟩ := Set.mem_mul.mp bad
    obtain ⟨h,hh,a,ha,encode⟩ := Set.mem_mul.mp hu
    exact outside (Set.mem_mul.mpr ⟨h,hh,a*y,Set.mem_mul.mpr
      ⟨a,ha,y,(Set.mem_singleton_iff.mp hy).symm ▸ hx,rfl⟩,by rw [←mul_assoc,encode,eq]⟩)
  let all := FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G)
  obtain ⟨N₁,_,lBound⟩ := separate_over_subgroup_ball m H R l g all left
  obtain ⟨N₂,inside₁,cBound⟩ := separate_over_subgroup_ball m A R c g N₁ center
  obtain ⟨N,inside₂,rBound⟩ := separate_over_subgroup_ball m B R r g N₂ right
  refine ⟨N,?_⟩
  intro h hh x hx y hy z hz read
  obtain ⟨w,hw,same⟩ := saturation_same_class hz
  let q := QuotientGroup.mk' N.toSubgroup
  have same' : q z=q w := same
  have common : q g=q (h*(x*w*y)) := by
    rw [←read]
    simp only [map_mul,same']
  have hBound : R < (wordDistance m).d 1 h := by
    by_contra! small
    have check := (lBound h hh small).refine (inside₂.trans inside₁)
    apply check.avoid_matching_product _ common
    exact Set.mem_mul.mpr ⟨h,Set.mem_singleton _,x*w*y,
      Set.mem_mul.mpr ⟨x*w,A.mul_mem hx hw.1,y,hy,rfl⟩,rfl⟩
  have xBound : R < (wordDistance m).d 1 x := by
    by_contra! small
    have check := (cBound x hx small).refine inside₂
    rw [mul_assoc x w y] at common
    apply check.avoid_matching_product _ common
    exact Set.mem_mul.mpr ⟨h,hh,x*(w*y),
      Set.mem_mul.mpr ⟨x,Set.mem_singleton _,w*y,B.mul_mem hw.2 hy,rfl⟩,rfl⟩
  have yBound : R < (wordDistance m).d 1 y := by
    by_contra! small
    rw [←mul_assoc h (x*w) y] at common
    apply (rBound y hy small).avoid_matching_product _ common
    exact Set.mem_mul.mpr ⟨h*(x*w),Set.mem_mul.mpr ⟨h,hh,x*w,A.mul_mem hx hw.1,rfl⟩,
      y,Set.mem_singleton _,rfl⟩
  exact ⟨hBound,xBound,yBound⟩

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.middle_translate_of_double_product_separable
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.exclude_short_outer_factors
