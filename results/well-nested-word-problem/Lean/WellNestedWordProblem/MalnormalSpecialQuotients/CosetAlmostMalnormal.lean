import WellNestedWordProblem.MalnormalSpecialQuotients.CoverCosetBijection

/-! Almost malnormality can be read directly from the intersections
of the stabilizers of tagged peripheral cosets. -/

namespace WellNestedWordProblem.CubicalGeometry.Depth

variable {G I : Type} [Group G] (P : I → Subgroup G)

theorem stabilizer_representative (i : I) (g : G) :
    MulAction.stabilizer G (representative P i g) = (P i).map (MulAut.conj g).toMonoidHom := by
  ext x
  change x • representative P i g = representative P i g ↔ x ∈ (P i).map (MulAut.conj g).toMonoidHom
  rw [fixes_rep]
  constructor
  · intro h
    refine ⟨g⁻¹*x*g,h,?_⟩
    change g*(g⁻¹*x*g)*g⁻¹ = x
    group
  · rintro ⟨a,ha,rfl⟩
    change g⁻¹*(g*a*g⁻¹)*g ∈ P i
    have eq : g⁻¹*(g*a*g⁻¹)*g = a := by group
    exact eq.symm ▸ ha

theorem cosets_separated_of_almost_malnormal
    (am : ∀ i j (g : G), Infinite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom :
      Subgroup G) → i = j ∧ g ∈ P i)
    (u v : Coset P)
    (live : Infinite (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G)) :
    u = v := by
  let a := u.coset.out
  let b := v.coset.out
  let g := a⁻¹*b
  have inside (x : (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G)) :
      a⁻¹*x.val*a ∈ P u.label ⊓ (P v.label).map (MulAut.conj g).toMonoidHom := by
    refine ⟨(fixes_coset P u x.val).mp x.property.1,?_⟩
    refine ⟨b⁻¹*x.val*b,(fixes_coset P v x.val).mp x.property.2,?_⟩
    change g*(b⁻¹*x.val*b)*g⁻¹ = a⁻¹*x.val*a
    dsimp only [g]
    group
  let f (x : (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G)) :
      (P u.label ⊓ (P v.label).map (MulAut.conj g).toMonoidHom : Subgroup G) := ⟨a⁻¹*x.val*a,inside x⟩
  have inj : Function.Injective f := by
    intro x y eq
    have keys : a⁻¹*x.val*a = a⁻¹*y.val*a := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel (mul_right_cancel keys))
  have inf := Infinite.of_injective f inj
  obtain ⟨label,mem⟩ := am u.label v.label g inf
  rcases u with ⟨i,q⟩
  rcases v with ⟨j,r⟩
  change i = j at label
  subst j
  have same : (QuotientGroup.mk q.out : G ⧸ P i) = QuotientGroup.mk r.out :=
    QuotientGroup.eq.mpr mem
  exact congrArg (Coset.mk i) ((QuotientGroup.out_eq' q).symm.trans (same.trans (QuotientGroup.out_eq' r)))

theorem almost_malnormal_of_cosets_separated
    (separated : ∀ u v : Coset P,
      Infinite (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) → u = v)
    (i j : I) (g : G)
    (live : Infinite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    i = j ∧ g ∈ P i := by
  have first : MulAction.stabilizer G (representative P i 1) = P i := by
    rw [stabilizer_representative,map_one]
    exact Subgroup.map_id _
  have second := stabilizer_representative P j g
  have same := separated (representative P i 1) (representative P j g) (by rwa [first,second])
  have label : i = j := congrArg Coset.label same
  refine ⟨label,?_⟩
  subst j
  have select : (QuotientGroup.mk 1 : G ⧸ P i) = QuotientGroup.mk g := coset_mk_inj P i same
  have base := QuotientGroup.eq.mp select
  simpa only [inv_one,one_mul] using base

end WellNestedWordProblem.CubicalGeometry.Depth

#print axioms WellNestedWordProblem.CubicalGeometry.Depth.cosets_separated_of_almost_malnormal
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.almost_malnormal_of_cosets_separated
