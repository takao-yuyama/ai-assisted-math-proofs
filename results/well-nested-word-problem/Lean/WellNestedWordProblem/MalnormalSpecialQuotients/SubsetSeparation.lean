import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualRetractSeparation

/-! Separating arbitrary finite products uses quotients that avoid
a specified set in one coset. Finite families can share a quotient. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
variable {G : Type} [Group G]

def SeparateIn (N : FiniteIndexNormalSubgroup G) (S : Set G) (g : G) : Prop :=
  ∀ x ∈ S, g⁻¹*x ∉ N.toSubgroup

def SubsetSeparable (S : Set G) : Prop :=
  ∀ g ∉ S, ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N S g

theorem SeparateIn.refine {N K : FiniteIndexNormalSubgroup G} {S : Set G} {g : G}
    (h : SeparateIn N S g) (inc : K.toSubgroup ≤ N.toSubgroup) : SeparateIn K S g :=
  fun x hx inside => h x hx (inc inside)

theorem separate_subgroup_as_set (H : Subgroup G) (h : Separates H) : SubsetSeparable (H : Set G) := by
  intro g miss
  obtain ⟨A,idx,inc,outside⟩ := h g miss
  let _ : A.FiniteIndex := idx
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup A.normalCore,?_⟩
  intro x hx same
  have together : g⁻¹*x∈A := A.normalCore_le same
  have inside : x∈A := inc hx
  have result := A.mul_mem inside (A.inv_mem together)
  apply outside
  rwa [show x*(g⁻¹*x)⁻¹=g by group] at result

theorem separates_subgroup_intersection {A B : Subgroup G} (hA : Separates A) (hB : Separates B) :
    Separates (A ⊓ B) := by
  intro x outside
  by_cases inside : x∈A
  · obtain ⟨K,fi,inc,miss⟩ := hB x (fun b => outside (⟨inside,b⟩ : x∈A ⊓ B))
    exact ⟨K,fi,inf_le_right.trans inc,miss⟩
  · obtain ⟨K,fi,inc,miss⟩ := hA x inside
    exact ⟨K,fi,inf_le_left.trans inc,miss⟩

theorem separate_finite_family {ι : Type} [Finite ι] (given : FiniteIndexNormalSubgroup G)
    (S : ι → Set G) (g : ι → G) (locally : ∀ i, ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (S i) (g i)) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup ≤ given.toSubgroup ∧ ∀ i, SeparateIn N (S i) (g i) := by
  classical
  choose K good using locally
  let A : Subgroup G := ⨅ i, (K i).toSubgroup
  let _ : A.FiniteIndex := Subgroup.finiteIndex_iInf (fun i => inferInstanceAs (K i).toSubgroup.FiniteIndex)
  let _ : A.Normal := ⟨fun x hx y => Subgroup.mem_iInf.mpr fun i =>
    (K i).isNormal'.conj_mem x (Subgroup.mem_iInf.mp hx i) y⟩
  let N := given ⊓ FiniteIndexNormalSubgroup.ofSubgroup A
  exact ⟨N,fun _ mem => mem.1,fun i => (good i).refine
      (fun _ mem => Subgroup.mem_iInf.mp mem.2 i)⟩

/-- Saturating a subgroup by a finite normal quotient gives a
finite-index subgroup containing it. -/
def saturation (I : Subgroup G) (N : FiniteIndexNormalSubgroup G) : Subgroup G :=
  let q := QuotientGroup.mk' N.toSubgroup
  (I.map q).comap q

instance instFiniteIndexSaturation (I : Subgroup G) (N : FiniteIndexNormalSubgroup G) : (saturation I N).FiniteIndex :=
  inferInstanceAs ((I.map (QuotientGroup.mk' N.toSubgroup)).comap (QuotientGroup.mk' N.toSubgroup)).FiniteIndex

theorem subgroup_le_saturation (I : Subgroup G) (N : FiniteIndexNormalSubgroup G) : I ≤ saturation I N :=
  fun x hx => ⟨x,hx,rfl⟩

theorem saturation_same_class {I : Subgroup G} {N : FiniteIndexNormalSubgroup G} {x : G}
    (hx : x ∈ saturation I N) : ∃ y ∈ I, (QuotientGroup.mk' N.toSubgroup) x = (QuotientGroup.mk' N.toSubgroup) y := by
  obtain ⟨y,hy,eq⟩ := hx
  exact ⟨y,hy,eq.symm⟩

theorem SeparateIn.avoid_matching_product {N : FiniteIndexNormalSubgroup G} {S : Set G} {g w : G}
    (h : SeparateIn N S g) (inside : w ∈ S)
    (same : (QuotientGroup.mk' N.toSubgroup) g = (QuotientGroup.mk' N.toSubgroup) w) : False :=
  h w inside (QuotientGroup.eq.mp same)

theorem separate_translate_at {N : FiniteIndexNormalSubgroup G} {S : Set G}
    (a b g : G) (h : SeparateIn N S (a⁻¹*g*b⁻¹)) :
    SeparateIn N (({a} : Set G)*S*({b} : Set G)) g := by
  intro z hz same
  obtain ⟨w,hw,b',hb',rfl⟩ := Set.mem_mul.mp hz
  have hb'' : b'=b := Set.mem_singleton_iff.mp hb'
  subst b'
  obtain ⟨a',ha',y,hy,rfl⟩ := Set.mem_mul.mp hw
  have ha'' : a'=a := Set.mem_singleton_iff.mp ha'
  subst a'
  let q := QuotientGroup.mk' N.toSubgroup
  have read : q g = q (a*y*b) := QuotientGroup.eq.mpr same
  have test : q (a⁻¹*g*b⁻¹) = q y := by
    simp only [map_mul,map_inv] at read ⊢
    rw [read]
    group
  exact h.avoid_matching_product hy test

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.separate_finite_family
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.separate_translate_at
