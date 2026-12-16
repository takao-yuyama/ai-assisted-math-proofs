import WellNestedWordProblem.CubicalGeometry.SynchronizedFaceCovers

/-! Match boundary covers across all the disconnected chamber
pieces. Taking the normal core in the whole reference group
also permits symmetries interchanging the two banks. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

variable {C R : Type} [Fintype C]
variable {I : C→Type} [∀ c,Fintype (I c)]
variable {A : C→Type} [∀ c,Group (A c)] {B : R→Type} [∀ r,Group (B r)]

theorem common_reference_boundary_covers
    (H : ∀ c,I c→Subgroup (A c)) (ref : ∀ c,I c→R)
    (f : ∀ c i,H c i→*B (ref c i))
    (injective : ∀ c i,Function.Injective (f c i))
    (finiteIndex : ∀ c i,(f c i).range.FiniteIndex)
    (deep : ∀ c,∃ U : ∀ i,FiniteIndexNormalSubgroup (H c i),
      ∀ N : ∀ i,Subgroup (H c i),(∀ i,(N i).Normal) → (∀ i,(N i).FiniteIndex) →
        (∀ i,N i≤(U i).toSubgroup) →
        ∃ K : FiniteIndexNormalSubgroup (A c),∀ i,K.toSubgroup.comap (H c i).subtype=N i) :
    ∃ T : ∀ r,FiniteIndexNormalSubgroup (B r),
      (∀ c i,(T (ref c i)).toSubgroup≤(f c i).range) ∧
      ∀ M : ∀ r,FiniteIndexNormalSubgroup (B r),
        (∀ r,(M r).toSubgroup≤(T r).toSubgroup) →
        ∃ K : ∀ c,FiniteIndexNormalSubgroup (A c),∀ c i,
          ((K c).toSubgroup.comap (H c i).subtype).map (f c i)=(M (ref c i)).toSubgroup := by
  classical
  choose U extend using deep
  let J (r : R) := {x : (c : C)×I c // ref x.1 x.2=r}
  let S (c : C) (i : I c) := (U c i).toSubgroup.map (f c i)
  have finiteS (c : C) (i : I c) : (S c i).FiniteIndex := by
    refine ⟨?_⟩
    rw [show (S c i).index=(U c i).toSubgroup.index*(f c i).range.index from
      Subgroup.index_map_of_injective _ (injective c i)]
    exact Nat.mul_ne_zero (U c i).isFiniteIndex'.index_ne_zero (finiteIndex c i).index_ne_zero
  let atRef (r : R) (x : J r) : Subgroup (B r) :=
    x.property ▸ S x.val.1 x.val.2
  have finiteR (r : R) (x : J r) : (atRef r x).FiniteIndex := by
    obtain ⟨⟨c,i⟩,rfl⟩ := x
    exact finiteS c i
  let common (r : R) := ⨅ x : J r,atRef r x
  let _ (r : R) : (common r).FiniteIndex := Subgroup.finiteIndex_iInf (finiteR r)
  let T (r : R) := FiniteIndexNormalSubgroup.ofSubgroup (common r).normalCore
  have contained (c : C) (i : I c) : (T (ref c i)).toSubgroup≤S c i :=
    (common _).normalCore_le.trans (iInf_le (atRef _) ⟨⟨c,i⟩,rfl⟩)
  have ranges (c : C) (i : I c) : (T (ref c i)).toSubgroup≤(f c i).range :=
    (contained c i).trans (Subgroup.map_le_range ..)
  refine ⟨T,ranges,?_⟩
  intro M under
  let N (c : C) (i : I c) := (M (ref c i)).toSubgroup.comap (f c i)
  have small (c : C) (i : I c) : N c i≤(U c i).toSubgroup := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := contained c i (under (ref c i) hx)
    exact injective c i eq ▸ hy
  have exists_ (c : C) : ∃ K : FiniteIndexNormalSubgroup (A c),
      ∀ i,K.toSubgroup.comap (H c i).subtype=N c i :=
    extend c (N c) (fun _=>inferInstance) (fun _=>inferInstance) (small c)
  choose K align using exists_
  refine ⟨K,fun c i=>?_⟩
  rw [align]
  exact Subgroup.map_comap_eq_self ((under (ref c i)).trans (ranges c i))

end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.common_reference_boundary_covers
