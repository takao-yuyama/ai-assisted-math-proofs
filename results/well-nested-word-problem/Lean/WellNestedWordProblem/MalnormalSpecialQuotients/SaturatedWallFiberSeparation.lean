import WellNestedWordProblem.MalnormalSpecialQuotients.SaturatedDoubleCosetFibers

/-! For a finite family of unions of saturated double cosets, one
normal refinement preserves every disjoint pair in every coarse fibre. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G I : Type} [Group G] [Finite I]

theorem finite_refinement_preserves_saturated_fiber_intersections
    (D : FiniteIndexNormalSubgroup G) (P Q : Subgroup G)
    (A : I→Subgroup G) (T : I→Type) [∀ i, Finite (T i)] (t : ∀ i, T i→G)
    (sep : ∀ i j (x y z : G), SubsetSeparable
      (((A i⊓D.toSubgroup).map (MulAut.conj x).toMonoidHom : Set G)*
        (((P⊓D.toSubgroup : Subgroup G) : Set G)*
          (((A j⊓D.toSubgroup).map (MulAut.conj y).toMonoidHom : Set G)*
            ((Q⊓D.toSubgroup).map (MulAut.conj z).toMonoidHom : Set G))))) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤D.toSubgroup ∧
      let S (i : I) (c : G⧸D.toSubgroup) := (⋃ a, saturatedDoubleCoset P (A i) Q (t i a))∩
        {g | (QuotientGroup.mk' D.toSubgroup) g=c}
      ∀ i j c, Disjoint (S i c) (S j c) → ImagesDisjoint N (S i c) (S j c) := by
  classical
  let q := QuotientGroup.mk' D.toSubgroup
  let P' := P⊓D.toSubgroup
  let Q' := Q⊓D.toSubgroup
  let S (i : I) (c : G⧸D.toSubgroup) := (⋃ a, saturatedDoubleCoset P (A i) Q (t i a))∩{g | q g=c}
  let Parts (i : I) (c : G⧸D.toSubgroup) := Σ a : T i, saturatedDoubleFiber P (A i) Q D (t i a) c
  let M (i : I) (c : G⧸D.toSubgroup) (k : Parts i c) :=
    saturatedFiberMiddle P (A i) Q D (t i k.1) c k.2
  let z (i : I) (c : G⧸D.toSubgroup) (k : Parts i c) :=
    saturatedFiberCenter P (A i) Q D (t i k.1) c k.2
  let F (i : I) (c : G⧸D.toSubgroup) (k : Parts i c) := saturatedDoubleCoset P' (M i c k) Q' (z i c k)
  have read (i : I) (c : G⧸D.toSubgroup) : S i c=⋃ k, F i c k := by
    ext g
    constructor
    · rintro ⟨inside,inFibre⟩
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp inside
      have member : g∈saturatedDoubleCoset P (A i) Q (t i a)∩{g | q g=c} := ⟨ha,inFibre⟩
      rw [saturated_double_coset_fiber_eq] at member
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp member
      exact Set.mem_iUnion.mpr ⟨⟨a,k⟩,hk⟩
    · intro some
      obtain ⟨⟨a,k⟩,hk⟩ := Set.mem_iUnion.mp some
      have member : g∈saturatedDoubleCoset P (A i) Q (t i a)∩{g | q g=c} := by
        rw [saturated_double_coset_fiber_eq]
        exact Set.mem_iUnion.mpr ⟨k,hk⟩
      exact ⟨Set.mem_iUnion.mpr ⟨a,member.1⟩,member.2⟩
  have include_part (i : I) (c : G⧸D.toSubgroup) (k : Parts i c) : F i c k⊆S i c := by
    rw [read]
    exact Set.subset_iUnion _ k
  let Test := Σ c : G⧸D.toSubgroup, Σ i : I, Σ j : I,
    {k : Parts i c × Parts j c // Disjoint (S i c) (S j c)}
  let _ (i : I) (c : G⧸D.toSubgroup) : Finite (Parts i c) :=
    inferInstanceAs (Finite (Σ a : T i, saturatedDoubleFiber P (A i) Q D (t i a) c))
  let _ : Finite Test := inferInstanceAs (Finite (Σ c : G⧸D.toSubgroup, Σ i : I, Σ j : I,
    {k : Parts i c × Parts j c // Disjoint (S i c) (S j c)}))
  have local_ (e : Test) : ∃ N : FiniteIndexNormalSubgroup G,
      ImagesDisjoint N (F e.2.1 e.1 e.2.2.2.val.1) (F e.2.2.1 e.1 e.2.2.2.val.2) := by
    obtain ⟨c,i,j,⟨u,v⟩,disj⟩ := e
    apply finite_separation_of_disjoint_saturated_double_cosets P' (M i c u) (M j c v) Q'
      (z i c u) (z j c v) (disj.mono (include_part _ _ _) (include_part _ _ _))
    exact sep i j _ _ _
  choose Ntest prevents using local_
  obtain ⟨N,below,finer⟩ := common_normal_refinement D Ntest
  refine ⟨N,below,?_⟩
  change ∀ i j c, Disjoint (S i c) (S j c) → ImagesDisjoint N (S i c) (S j c)
  intro i j c disj x hx y hy
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (read i c ▸ hx)
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (read j c ▸ hy)
  let test : Test := ⟨c,i,j,⟨u,v⟩,disj⟩
  exact ((prevents test).refine (finer test)) x hu y hv

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_refinement_preserves_saturated_fiber_intersections
