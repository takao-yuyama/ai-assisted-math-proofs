import WNFreeFactorPair
import WNBassOneEndedFactor

namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.ResidualFreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G J:Type} [Group G] [Group J]

theorem word_problem_of_embedding [Group.FG J] (wp:HasWellNestedWordProblem G)
    (e:J→*G) (inj:Function.Injective e) : HasWellNestedWordProblem J := by
  obtain ⟨T,ev,⟨m⟩⟩ := fg_marking J
  obtain ⟨A,v,⟨mg⟩,gram⟩ := wp
  exact (hasWellNestedWordProblem_iff_isWellNestedMCFL m).mpr (subgroup_word_problem (val:=ev) mg m.letters m.all e inj (map_one e) (map_mul e) gram)

theorem torsionfree_preimage (nt:∀g:G,IsOfFinOrder g → g = 1) (e:J→*G) (inj:Function.Injective e) :
    ∀x:J,IsOfFinOrder x→x=1 := by
  intro x hx
  obtain ⟨n,pos,eq⟩ := hx.exists_pow_eq_one
  exact inj ((nt (e x) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [←map_pow,eq,map_one]⟩)).trans (map_one e).symm)

theorem fg_factor [Group.FG J] (d:Factorization J) (i:d.I) : Group.FG (d.F i) := by
  let _ : Group.FG (Monoid.CoprodI d.F) := Group.fg_of_surjective (f:=d.iso.symm.toMonoidHom) d.iso.symm.surjective
  exact FreeFactors.factor_fg d.F i

/-- A free-product counterexample has a non-virtually-free factor,
without any finiteness assumption on finite quotients. -/
private theorem bad_factor [Group.FG J] (d:Factorization J)
    (nt:∀x:J,IsOfFinOrder x→x=1) (bad:¬∃H:Subgroup J,H.FiniteIndex∧IsFreeGroup H) :
    ∃i,¬∃H:Subgroup (d.F i),H.FiniteIndex∧IsFreeGroup H := by
  let _ : Group.FG (Monoid.CoprodI d.F) := Group.fg_of_surjective (f:=d.iso.symm.toMonoidHom) d.iso.symm.surjective
  by_contra! all
  have free (i:d.I) : IsFreeGroup (d.F i) := by
    let _ := FreeFactors.factor_fg d.F i
    let e := d.iso.toMonoidHom.comp (Monoid.CoprodI.of (i:=i))
    exact FreeFactors.free_of_virtually_free (torsionfree_preimage nt e (d.iso.injective.comp (Monoid.CoprodI.of_injective i))) (all i)
  let _ : ∀i,IsFreeGroup (d.F i) := free
  let _ : IsFreeGroup J := IsFreeGroup.ofMulEquiv d.iso
  exact bad ⟨⊤,inferInstance,IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩

/-- The subgroup is chosen with least generator rank among all finitely
generated non-virtually-free subgroups of the ambient group. -/
theorem one_ended_of_rank_descent [Group.FG G] (wp:HasWellNestedWordProblem G)
    (nt:∀x:G,IsOfFinOrder x→x=1) (bad:¬∃H:Subgroup G,H.FiniteIndex∧IsFreeGroup H)
    (drop:∀(J:Type) [Group J] [Group.FG J] (d:Factorization J),1<Fintype.card d.I → ∀i,@Group.rank (d.F i) _ (fg_factor d i) < Group.rank J) :
    ∃(J:Type) (_:Group J) (e:J→*G),Function.Injective e∧Group.FG J∧Infinite J∧
      HasWellNestedWordProblem J∧(∀x:J,IsOfFinOrder x→x=1)∧(¬∃H:Subgroup J,H.FiniteIndex∧IsFreeGroup H)∧
      ∀{T:Type} {v:T→J},MullerSchupp.CenterGeometry.Marking v→WellNestedWordProblem.Geometry.RayBoundary.OneEnded v := by
  classical
  let occurs (n:Nat) := ∃(J:Type) (_:Group J) (e:J→*G) (fg:Group.FG J),Function.Injective e∧@Group.rank J _ fg=n∧¬∃H:Subgroup J,H.FiniteIndex∧IsFreeGroup H
  have base : ∃n,occurs n := ⟨_,G,_,MonoidHom.id G,inferInstance,Function.injective_id,rfl,bad⟩
  obtain ⟨J,group,e,fg,inj,count,nvf⟩ := Nat.find_spec base
  let _ := fg
  have tf := torsionfree_preimage nt e inj
  have ind : Indecomposable J := by
    intro d
    by_contra! many
    obtain ⟨i,nfree⟩ := bad_factor d tf nvf
    let _ : Group.FG (Monoid.CoprodI d.F) := Group.fg_of_surjective (f:=d.iso.symm.toMonoidHom) d.iso.symm.surjective
    let f := d.iso.toMonoidHom.comp (Monoid.CoprodI.of (i:=i))
    let _ := fg_factor d i
    have better : occurs (Group.rank (d.F i)) := ⟨d.F i,_,e.comp f,inferInstance,
      inj.comp (d.iso.injective.comp (Monoid.CoprodI.of_injective i)),rfl,nfree⟩
    have below := drop J d many i
    exact (Nat.find_min base (below.trans_eq count)) better
  have infJ : Infinite J := by
    by_contra! finite
    let _ := finite
    exact nvf ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup J).mp finite_free)
  exact ⟨J,group,e,inj,fg,infJ,word_problem_of_embedding wp e inj,tf,nvf,fun m=>BassSerre.one_ended_of_indecomposable m tf ind nvf⟩

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.one_ended_of_rank_descent
