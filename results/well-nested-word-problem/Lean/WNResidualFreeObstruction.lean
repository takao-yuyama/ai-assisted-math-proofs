import WNResidualFreeMaximal
import WNFreeAlternativeClassification

namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.ResidualFreeFactors WNPlane
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G]

/-- A torsion-free residually finite subgroup of finite index in a
putative counterexample has a finitely generated freely indecomposable
non-virtually-free factor. Its actual word problem is well-nested. -/
theorem indecomposable_counterexample (H:Subgroup G) [H.FiniteIndex] [Group.FG H]
    [Group.ResiduallyFinite H] [Nontrivial H] (nt:∀x∈H,IsOfFinOrder x→x=1)
    (wp:HasWellNestedWordProblem G) (bad:¬∃L:Subgroup G,L.FiniteIndex ∧ IsFreeGroup L) :
    ∃(J:Type) (_:Group J) (e:J→*G), Function.Injective e ∧ Group.FG J ∧ Indecomposable J ∧
      HasWellNestedWordProblem J ∧ (∀x:J,IsOfFinOrder x→x=1) ∧
      (¬∃L:Subgroup J,L.FiniteIndex ∧ IsFreeGroup L) ∧ (∃p:FreeGroup Bool→*J,Function.Injective p) := by
  obtain ⟨d,parts⟩ := indecomposable_factors (G:=H)
  obtain ⟨i,fg,nvf⟩ := FreeFactors.nonfree_factor d.F H d.iso nt bad
  let _ := fg
  let e := H.subtype.comp (d.iso.toMonoidHom.comp (Monoid.CoprodI.of (M:=d.F) (i:=i)))
  have inj : Function.Injective e := H.subtype_injective.comp (d.iso.injective.comp (Monoid.CoprodI.of_injective _))
  obtain ⟨T,ev,⟨m⟩⟩ := fg_marking (d.F i)
  obtain ⟨_,_,⟨mg⟩,gw⟩ := wp
  have jw : HasWellNestedWordProblem (d.F i) := (hasWellNestedWordProblem_iff_isWellNestedMCFL m).mpr
    (subgroup_word_problem (val:=ev) mg m.letters m.all e inj (map_one e) (map_mul e) gw)
  refine ⟨d.F i,_,e,inj,fg,(parts i).2,jw,?_,nvf,?_⟩
  · intro x hx
    obtain ⟨n,pos,pow⟩ := hx.exists_pow_eq_one
    have mapped : IsOfFinOrder (e x) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n,pos,by rw [←map_pow,pow,map_one]⟩
    exact inj ((nt (e x) (Subtype.coe_prop _) mapped).trans (map_one e).symm)
  · by_contra missing
    exact nvf ((without_free_subgroup missing).1.mp jw)

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.indecomposable_counterexample
