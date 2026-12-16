import WellNestedWordProblem.CubicalGeometry.FillingHyperbolicFillings

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] [Fintype I]
variable {H:I→Subgroup G} [DecidableEq (Coset H)] {F:Family H}
variable {K:∀i,Subgroup (H i)} {bad:∀c:F.configs,Finset (setwise G c.val)}

/-- Every original intersection at maximal height has finite image
in the filling. This does not assume that intersections in the quotient
are images of the corresponding intersections before filling. -/
theorem Filling.finite_deep_image (f:Filling F K bad) (c:Finset (Coset H)) (hc:c.card=F.depth) :
    Finite ((pointwise G c).map (QuotientGroup.mk' f.kernel)) := by
  classical
  let π:=QuotientGroup.mk' f.kernel
  cases finite_or_infinite (pointwise G c) with
  | inl small =>
    exact Finite.of_surjective (π.subgroupMap (pointwise G c)) (π.subgroupMap_surjective _)
  | inr live =>
    obtain ⟨g,mem⟩:=F.complete c hc live
    let u:F.configs:=⟨g • c,mem⟩
    let P:=setwise G u.val
    let _ : Finite (π.comp P.subtype).range:=f.finite_peripheral u
    let emb (z:(pointwise G c).map π):(π.comp P.subtype).range:=⟨MulAut.conj (π g) z.val,by
      obtain ⟨a,ha,eq⟩:=z.property
      have into:MulAut.conj g a∈pointwise G (g • c) := by rw [smul_pointwise]; exact ⟨a,ha,rfl⟩
      refine ⟨⟨MulAut.conj g a,pointwise_le G _ into⟩,?_⟩
      change π (MulAut.conj g a)=MulAut.conj (π g) z.val
      simp [MulAut.conj_apply,←eq]⟩
    exact Finite.of_injective emb (fun a b h=>Subtype.ext ((MulAut.conj (π g)).injective (congrArg Subtype.val h)))

/-- At height one, every original subgroup has finite image, including
subgroups whose singleton coset is not a chosen peripheral representative. -/
theorem Filling.height_one (f:Filling F K bad) (one:F.depth=1) (i:I) :
    Finite ((H i).map (QuotientGroup.mk' f.kernel)) := by
  classical
  let u:=representative H i 1
  have eq:pointwise G {u}=H i := by
    ext g
    rw [mem_fixingSubgroup_iff]
    simp [u,fixes_rep]
  rw [←eq]
  exact f.finite_deep_image {u} ((Finset.card_singleton _).trans one.symm)

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.Filling.finite_deep_image
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.Filling.height_one
