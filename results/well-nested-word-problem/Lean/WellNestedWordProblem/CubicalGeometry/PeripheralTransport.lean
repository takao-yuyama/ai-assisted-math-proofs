import WellNestedWordProblem.CubicalGeometry.CosetWindow

/-! Distinct left cosets of the induced peripherals have finite common
stabilizer. Transporters between pairs meeting a prescribed finite
window form a finite set. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
variable {G I X : Type} [Group G]

theorem cosets_almost_malnormal (P : I → Subgroup G)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) →
      i = j ∧ r ∈ P i) (a b : Coset P) (ne : a ≠ b) :
    Finite (MulAction.stabilizer G a ⊓ MulAction.stabilizer G b : Subgroup G) := by
  by_contra! live
  let H := MulAction.stabilizer G a ⊓ MulAction.stabilizer G b
  let u := a.coset.out
  let v := b.coset.out
  let D := P a.label ⊓ (P b.label).map (MulAut.conj (u⁻¹*v)).toMonoidHom
  let embed (z : H) : D := ⟨u⁻¹*z.val*u,(fixes_coset P a z.val).mp z.property.1,
    ⟨v⁻¹*z.val*v,(fixes_coset P b z.val).mp z.property.2,by
      change (u⁻¹*v)*(v⁻¹*z.val*v)*(u⁻¹*v)⁻¹ = u⁻¹*z.val*u
      group⟩⟩
  have large : Infinite D := Infinite.of_injective embed (fun p q e => Subtype.ext (by
    have h := congrArg (fun x : D => u*x.val*u⁻¹) e
    simpa [embed,mul_assoc] using h))
  obtain ⟨lab,eq⟩ := am a.label b.label (u⁻¹*v) large
  apply ne
  cases a with | mk i s =>
    cases b with | mk j t =>
      change i = j at lab
      subst j
      apply congrArg (Coset.mk i)
      have q : (QuotientGroup.mk s.out : G ⧸ P i) = QuotientGroup.mk t.out := QuotientGroup.eq.mpr eq
      simpa only [QuotientGroup.out_eq'] using q

theorem finite_window_transport [MulAction G X] (W : Finset X)
    (fixed : ∀a∈W,Finite (MulAction.stabilizer G a)) :
    {g : G | ∃ a ∈ W, g • a ∈ W}.Finite := by
  classical
  have pair (a b : W) : {g : G | g • a.val = b.val}.Finite := by
    by_cases ok : ∃ s : G, s • a.val = b.val
    · obtain ⟨s,hit⟩ := ok
      have _ := fixed a.val a.property
      refine (Set.finite_range (fun k : MulAction.stabilizer G a.val => s*k.val)).subset ?_
      intro g hg
      have h : s⁻¹*g ∈ MulAction.stabilizer G a.val := by
        change (s⁻¹*g) • a.val = a.val
        rw [mul_smul,show g • a.val = b.val from hg,←hit,inv_smul_smul]
      exact ⟨⟨s⁻¹*g,h⟩,by simp⟩
    · exact Set.finite_empty.subset (fun g h => (ok ⟨g,h⟩).elim)
  have finite := Set.finite_iUnion (fun a : W => Set.finite_iUnion (pair a))
  apply finite.subset
  rintro g ⟨a,ha,hb⟩
  exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,Set.mem_iUnion.mpr ⟨⟨g • a,hb⟩,rfl⟩⟩

theorem pair_transporters [MulAction G X] (W : Finset X)
    (am : ∀a b : X, a ≠ b → Finite (MulAction.stabilizer G a ⊓ MulAction.stabilizer G b : Subgroup G)) :
    {g : G | ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ g • a ∈ W ∧ g • b ∈ W}.Finite := by
  classical
  let pairs := (W ×ˢ W).filter (fun p : X × X => p.1 ≠ p.2)
  have fixed (p : X × X) (mem : p ∈ pairs) : Finite (MulAction.stabilizer G p) := by
    have eq : MulAction.stabilizer G p = MulAction.stabilizer G p.1 ⊓ MulAction.stabilizer G p.2 := by
      ext g
      simp [MulAction.mem_stabilizer_iff,Prod.ext_iff]
    exact eq ▸ am _ _ (Finset.mem_filter.mp mem).2
  apply (finite_window_transport pairs fixed).subset
  rintro g ⟨a,ha,b,hb,diff,ag,bg⟩
  refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,diff⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ag,bg⟩,?_⟩⟩
  exact fun eq => diff (MulAction.injective g eq)

#print axioms cosets_almost_malnormal
#print axioms pair_transporters
end WellNestedWordProblem.CubicalGeometry.Depth
