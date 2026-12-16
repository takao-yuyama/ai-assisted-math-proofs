import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation

/-! A product of two subgroups with finite-index refinements is
contained in finitely many translates of any subgroup containing
the refinements. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
variable {G : Type} [Group G]

private theorem left_representative {A K : Subgroup G} (a : A) :
    ((a : A ⧸ K.subgroupOf A).out⁻¹ * a).val∈K := by
  let q : A ⧸ K.subgroupOf A := QuotientGroup.mk a
  change q.out⁻¹*a∈K.subgroupOf A
  exact QuotientGroup.leftRel_apply.mp (Quotient.exact (show ⟦q.out⟧=⟦a⟧ from q.out_eq))

private theorem right_representative {A K : Subgroup G} (a : A) :
    (a * ((a⁻¹ : A) : A ⧸ K.subgroupOf A).out).val∈K := by
  have one := left_representative (K := K) a⁻¹
  have two := K.inv_mem one
  simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv] using two

/-- Finitely many translated products suffice when both refinements have
finite index in the corresponding factors. -/
theorem separate_with_finite_coset_products (C : Set G) (A B A' B' S : Subgroup G)
    [(A'.subgroupOf A).FiniteIndex] [(B'.subgroupOf B).FiniteIndex]
    (aS : A'≤S) (bS : B'≤S) (g : G)
    (each : ∀ a∈A, ∀ b∈B, ∃ N : FiniteIndexNormalSubgroup G,
      SeparateIn N (C*(({a} : Set G)*(S : Set G)*({b} : Set G))) g) :
    ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (C*((A : Set G)*(B : Set G))) g := by
  classical
  let Z := (A ⧸ A'.subgroupOf A) × (B ⧸ B'.subgroupOf B)
  let a (u : Z) := u.1.out.val
  let b (u : Z) := u.2.out.val⁻¹
  let target (u : Z) := C*(({a u} : Set G)*(S : Set G)*({b u} : Set G))
  have local_ (u : Z) : ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N (target u) g :=
    each (a u) u.1.out.property (b u) (B.inv_mem u.2.out.property)
  obtain ⟨N,_,tested⟩ := separate_finite_family (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G)) target (fun _ => g) local_
  refine ⟨N,?_⟩
  intro w hw
  obtain ⟨c,hc,ab,hab,rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hab
  let x' : A := ⟨x,hx⟩
  let y' : B := ⟨y,hy⟩
  let u : Z := (QuotientGroup.mk x',QuotientGroup.mk y'⁻¹)
  let k := (u.1.out⁻¹*x').val
  let l := (y'*u.2.out).val
  have hk : k∈S := aS (left_representative (K := A') x')
  have hl : l∈S := bS (right_representative (K := B') y')
  have form : (a u*(k*l))*b u=x*y := by
    change (u.1.out.val*((u.1.out.val⁻¹*x)*(y*u.2.out.val)))*u.2.out.val⁻¹=x*y
    group
  have inside : c*(x*y) ∈ target u := Set.mem_mul.mpr ⟨c,hc,x*y,
    Set.mem_mul.mpr ⟨a u*(k*l),Set.mem_mul.mpr ⟨a u,Set.mem_singleton _,k*l,S.mul_mem hk hl,rfl⟩,
      b u,Set.mem_singleton _,form⟩,rfl⟩
  exact tested u _ inside

/-- Translated copies of a separable intermediate subgroup suffice
to separate the two-factor product. -/
theorem separate_using_intermediate_subgroup (A B A' B' S : Subgroup G)
    [(A'.subgroupOf A).FiniteIndex] [(B'.subgroupOf B).FiniteIndex]
    (aS : A'≤S) (bS : B'≤S) (sep : Separates S)
    (g : G) (outside : ∀ a∈A, ∀ b∈B, ∀ z∈S, a*z*b≠g) :
    ∃ N : FiniteIndexNormalSubgroup G, SeparateIn N ((A : Set G)*(B : Set G)) g := by
  have result := separate_with_finite_coset_products ({1} : Set G) A B A' B' S aS bS g ?_
  · simpa only [Set.singleton_one,one_mul] using result
  · intro a ha b hb
    have miss : a⁻¹*g*b⁻¹∉S := by
      intro h
      apply outside a ha b hb _ h
      group
    obtain ⟨N,avoids⟩ := separate_subgroup_as_set S sep _ miss
    refine ⟨N,?_⟩
    simpa only [Set.singleton_one,one_mul] using separate_translate_at a b g avoids

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.separate_with_finite_coset_products
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.separate_using_intermediate_subgroup
