import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteMetricOrbitBanks

/-! The original group slice of a finite frame product has
finitely many site orbits. The same slice inherits the proper
metric orbit bounds by injectivity of its inclusion. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {G Q X : Type} [Group G] [Group Q] [Finite Q] [MulAction (G×Q) X]

theorem finite_orbits_of_slice_action [Finite (Orbit (G×Q) X)] :
    letI : MulAction G X := MulAction.compHom X (MonoidHom.inl G Q)
    Finite (Orbit G X) := by
  let _ : MulAction G X := MulAction.compHom X (MonoidHom.inl G Q)
  let V := (Orbit (G×Q) X)×Q
  let site (i : V) := ((1,i.2) : G×Q) • i.1.out
  apply Finite.of_surjective (point G ∘ site)
  intro o
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective o
  let c := point (G×Q) x
  obtain ⟨⟨g,q⟩,read⟩ := Quotient.exact (Quotient.out_eq c).symm
  have move : g • site (c,q)=x := by
    change ((g,1) : G×Q) • (((1,q) : G×Q) • c.out)=x
    rw [←mul_smul,Prod.mk_mul_mk,mul_one,one_mul]
    exact read
  refine ⟨(c,q),?_⟩
  exact (orbit_move g (site (c,q))).symm.trans (congrArg (point G) move)

theorem slice_orbit_metric_proper (D : Distance X)
    (proper : ∀ x r,{g : G×Q | D.d x (g • x)≤r}.Finite) :
    letI : MulAction G X := MulAction.compHom X (MonoidHom.inl G Q)
    ∀ x r,{g : G | D.d x (g • x)≤r}.Finite := by
  let _ : MulAction G X := MulAction.compHom X (MonoidHom.inl G Q)
  intro x r
  apply (proper x r).preimage (f := fun g : G=>(g,(1 : Q)))
  intro g _ h _ eq
  exact congrArg Prod.fst eq

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_orbits_of_slice_action
