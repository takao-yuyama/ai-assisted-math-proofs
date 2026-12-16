import WellNestedWordProblem.CubicalGeometry.LongFillings

/-! Normal generation by kernels on local subgroups is preserved by
composition of surjective homomorphisms. This controls square-loop
fillings without successively reconstructing cube complexes. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
variable {I G A B:Type} [Group G] [Group A] [Group B]

def LocallyGenerated (H:I→Subgroup G) (π:G→*A):Prop:=
  ∀N:Subgroup G,N.Normal → (∀i (g:G),g∈H i → π g=1 → g∈N) → π.ker≤N

theorem LocallyGenerated.id (H:I→Subgroup G):LocallyGenerated H (MonoidHom.id G):=by
  intro N _ _ g hg
  exact (show g=1 from hg) ▸ N.one_mem

theorem LocallyGenerated.comp {H:I→Subgroup G} {π:G→*A} {θ:A→*B} (onto:Function.Surjective π)
    (before:LocallyGenerated H π) (after:LocallyGenerated (fun i=>(H i).map π) θ):LocallyGenerated H (θ.comp π):=by
  intro N normal controlled
  have first:π.ker≤N:=before N normal (fun i g h z=>controlled i g h (by simp [z]))
  have next:θ.ker≤N.map π:=after _ (normal.map π onto) (by
    rintro i _ ⟨x,h,rfl⟩ killed
    exact ⟨x,controlled i x h killed,rfl⟩)
  intro g eq
  obtain ⟨x,mem,same⟩:=next (show π g∈θ.ker from eq)
  have dif:x⁻¹*g∈N:=first (show π (x⁻¹*g)=1 by simp [same])
  simpa using N.mul_mem mem dif

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

theorem Filling.locally_generated {J X:Type} [GroupLaw X] {H:J→Subgroup X} [DecidableEq (Coset H)]
    {F:Family H} {K:(j:J)→Subgroup (H j)} {bad:(c:F.configs)→Finset (setwise X c.val)}
    (f:Filling F K bad):LocallyGenerated H (QuotientGroup.mk' f.kernel):=by
  intro N norm tests
  rw [QuotientGroup.ker_mk']
  apply Subgroup.normalClosure_le_normal
  intro g hg
  obtain ⟨i,r,h,_,eq⟩:=f.relations_incident hg
  have inv':r⁻¹*g*r=h.val:=by rw [←eq]; group
  have z:g∈f.kernel:=Subgroup.subset_normalClosure hg
  have tor:h.val∈f.kernel:=by
    rw [←inv']
    simpa using (inferInstance:f.kernel.Normal).conj_mem g z r⁻¹
  have mh:=tests i h.val h.property ((QuotientGroup.eq_one_iff h.val).mpr tor)
  exact eq ▸ norm.conj_mem h.val mh r

#print axioms LocallyGenerated.comp
#print axioms Filling.locally_generated
end WellNestedWordProblem.CubicalGeometry.Depth
