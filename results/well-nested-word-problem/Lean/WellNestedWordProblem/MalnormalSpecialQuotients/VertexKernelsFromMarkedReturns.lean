import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedBoundaryNormalCores

/-! Return subgroups at both incidences may come from different
based developments. After transporting them to the vertex group,
their common marked trace survives ambient normal cores. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise

variable {G H I : Type} [Group G] [Group H] [Finite I]

theorem finite_vertex_kernel_from_marked_returns
    (φ : I → H →* G) (K B W : I → Subgroup G) [∀ i, (W i).FiniteIndex]
    (given : FiniteIndexNormalSubgroup G) (R : Subgroup H)
    (trace : ∀ i, (W i).comap (φ i) = R)
    (closed : ∀ i k, k ∈ K i → ∀ w ∈ W i, k*w*k⁻¹ ∈ W i)
    (other : ∀ i j (g : G), ¬(i=j ∧ g ∈ (K i : Set G)*(φ j).range) →
      ∀ x : H, g*φ j x*g⁻¹ ∈ B i → g*φ j x*g⁻¹ ∈ W i)
    (deep : ∀ j, R ≤ given.toSubgroup.comap (φ j) ∧ ∀ i, R ≤ (B i).normalCore.comap (φ j)) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup ≤ given.toSubgroup ∧
      ∀ i, N.toSubgroup.comap (φ i) = R.normalCore := by
  classical
  let J : Subgroup G := ⨅ i, (W i).normalCore
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  let _ : J.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  let N := given ⊓ FiniteIndexNormalSubgroup.ofSubgroup J
  refine ⟨N,fun _ h=>h.1,fun j=>?_⟩
  ext x
  constructor
  · rintro ⟨_,member⟩ h
    have localCore := Subgroup.mem_iInf.mp member j
    have inner : φ j (h*x*h⁻¹) ∈ W j := by
      rw [map_mul,map_mul,map_inv]
      exact localCore (φ j h)
    exact (congrArg (fun S : Subgroup H=>h*x*h⁻¹∈S) (trace j)).mp inner
  · intro member
    have hx := Subgroup.normalCore_le R member
    refine ⟨(deep j).1 hx,Subgroup.mem_iInf.mpr (fun i=>?_ )⟩
    change ∀ g : G, g*φ j x*g⁻¹∈W i
    intro g
    by_cases pair : i=j ∧ g∈(K i : Set G)*(φ j).range
    · obtain ⟨rfl,inPair⟩ := pair
      obtain ⟨k,hk,q,⟨h,rfl⟩,rfl⟩ := Set.mem_mul.mp inPair
      have inner : φ i (h*x*h⁻¹) ∈ W i :=
        (congrArg (fun S : Subgroup H=>h*x*h⁻¹∈S) (trace i)).mpr (member h)
      rw [map_mul,map_mul,map_inv] at inner
      rw [show (k*φ i h)*φ i x*(k*φ i h)⁻¹=k*(φ i h*φ i x*(φ i h)⁻¹)*k⁻¹ by group]
      exact closed i k hk _ inner
    · exact other i j g pair x ((deep j).2 i hx g)

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_vertex_kernel_from_marked_returns
