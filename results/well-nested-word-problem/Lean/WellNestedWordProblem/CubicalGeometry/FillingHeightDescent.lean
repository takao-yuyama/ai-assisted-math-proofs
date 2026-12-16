import WellNestedWordProblem.CubicalGeometry.FilledHeight

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] [Fintype I]
variable {H:I→Subgroup G} [DecidableEq (Coset H)] {F:Family H}
variable {K:∀i,Subgroup (H i)} {bad:∀c:F.configs,Finset (setwise G c.val)}

omit [Fintype I] in
private theorem singleton_stabilizer {Q:Type} [Group Q] (D:I→Subgroup Q) [DecidableEq (Coset D)] (x:Coset D) :
    pointwise Q {x}=(D x.label).map (MulAut.conj x.coset.out).toMonoidHom := by
  ext g
  simp only [mem_fixingSubgroup_iff,Finset.mem_coe,Finset.mem_singleton,forall_eq,fixes_coset]
  constructor
  · intro mem
    exact ⟨_,mem,by simp [MulAut.conj_apply,mul_assoc]⟩
  · rintro ⟨a,mem,rfl⟩
    simpa [MulAut.conj_apply,mul_assoc] using mem

/-- In height one there are no new infinite common stabilizers in the
filled group, even for configurations that did not appear before filling. -/
theorem Filling.height_one_ends (f:Filling F K bad) (one:F.depth=1) :
    let π:=QuotientGroup.mk' f.kernel
    let D:=fun i=>(H i).map π
    ∀c:Finset (Coset D),c.Nonempty → Finite (pointwise (G⧸f.kernel) c) := by
  classical
  intro π D c live
  obtain ⟨x,hx⟩:=live
  let _ : Finite (D x.label):=f.height_one one x.label
  let J:=pointwise (G⧸f.kernel) {x}
  have sub:pointwise (G⧸f.kernel) c≤J := by
    intro g h
    apply (mem_fixingSubgroup_iff _).mpr
    intro z hz
    have eq:z=x := by simpa using hz
    subst z
    exact (mem_fixingSubgroup_iff _).mp h x hx
  have _ : Finite J:=by
    dsimp [J]; rw [singleton_stabilizer]
    let s:=(MulAut.conj x.coset.out).toMonoidHom
    exact Finite.of_surjective (s.subgroupMap _) (s.subgroupMap_surjective _)
  exact Finite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)

noncomputable def projectCoset {Q:Type} [Group Q] (H:I→Subgroup G) (π:G→*Q) (x:Coset H) :
    Coset (fun i=>(H i).map π) := representative _ x.label (π x.coset.out)

/-- It suffices to lift an infinite subgroup of each putative deepest
intersection in the filled group. No equality of intersections or
index bound is required. -/
theorem Filling.height_drop_of_lifts (f:Filling F K bad) :
    let π:=QuotientGroup.mk' f.kernel
    let Q:=G⧸f.kernel
    let D:=fun i=>(H i).map π
    ∀[DecidableEq (Coset D)],
    (∀c:Finset (Coset D),c.card=F.depth → Infinite (pointwise Q c) →
      ∃s:Finset (Coset H),s.image (projectCoset H π)=c ∧ Infinite ((pointwise G s).map π)) →
    ∀c:Finset (Coset D),Infinite (pointwise Q c) → c.card<F.depth := by
  intro π Q D dec lift c live
  classical
  by_contra! high
  obtain ⟨u,sub,size⟩:=Finset.exists_subset_card_eq high
  have embeds:pointwise Q c≤pointwise Q u := by
    intro g hg
    exact (mem_fixingSubgroup_iff _).mpr (fun x hx=>(mem_fixingSubgroup_iff _).mp hg x (sub hx))
  let _:=live
  have lu:Infinite (pointwise Q u):=Infinite.of_injective (Subgroup.inclusion embeds) (Subgroup.inclusion_injective _)
  obtain ⟨s,hit,seen⟩:=lift u size lu
  have ls:Infinite (pointwise G s):=Infinite.of_surjective (π.subgroupMap _) (π.subgroupMap_surjective _)
  have card:s.card=F.depth:=le_antisymm (F.height s ls) (size ▸ hit ▸ Finset.card_image_le)
  exact @not_finite _ seen (f.finite_deep_image s card)

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.Filling.height_one_ends
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.Filling.height_drop_of_lifts
