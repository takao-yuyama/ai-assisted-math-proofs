import WellNestedWordProblem.CubicalGeometry.FillingAuxiliaryIntersections
import WellNestedWordProblem.CubicalGeometry.FillingHeightDescent

/-! Conjugation and finite intersection preserve the incidence
condition required for a quasiconvex subgroup in a filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G I J : Type} [GroupLaw G] {P:I→Subgroup G} {N:(i:I)→Subgroup (P i)}

private theorem wider {L U V : Subgroup G} (le : U≤V) (x:G)
    (big : Infinite (L⊓U.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G)) :
    Infinite (L⊓V.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) := by
  let _ := big
  let sub := inf_le_inf_left L (Subgroup.map_mono (f:=(MulAut.conj x⁻¹).toMonoidHom) le)
  exact Infinite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)

theorem Compatible.conjugate {H : Subgroup G} (ok : Compatible P N H) (g : G) :
    Compatible P N (H.map (MulAut.conj g).toMonoidHom) := by
  intro i x large n mem
  let y := g⁻¹*x
  have eq : (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj x⁻¹).toMonoidHom=H.map (MulAut.conj y⁻¹).toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext a
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,y]
    group
  rw [eq] at large
  have into := ok i y large n mem
  exact ⟨_,into,by change g*(y*n.val*y⁻¹)*g⁻¹=_; dsimp [y]; group⟩

theorem Compatible.configuration (H : J→Subgroup G) [DecidableEq (Coset H)] (ok : ∀j,Compatible P N (H j))
    (s : Finset (Coset H)) : Compatible P N (pointwise G s) := by
  intro i x large n mem
  apply (mem_fixingSubgroup_iff G).mpr
  intro u hu
  have le : pointwise G s ≤ MulAction.stabilizer G u := fun z hz => (mem_fixingSubgroup_iff G).mp hz u hu
  have ok' := (ok u.label).conjugate u.coset.out
  rw [←coset_stabilizer H u] at ok'
  exact ok' i x (wider le x large) n mem

#print axioms Compatible.configuration
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
