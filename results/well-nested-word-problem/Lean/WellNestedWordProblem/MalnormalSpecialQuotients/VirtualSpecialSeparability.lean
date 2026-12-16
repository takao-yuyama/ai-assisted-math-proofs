import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexLocalModel
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleProductSeparation

/-! Quasiconvex subgroup separability passes from a finite special
model to its finite-index overgroup. This allows finite wall-contact
tests on a different cubulation of that overgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G : Type} [Group G]

theorem separates_of_finite_index_normal_intersection (K : FiniteIndexNormalSubgroup G)
    (H : Subgroup G) (sep : Separates (H.subgroupOf K.toSubgroup)) : Separates H := by
  intro x outside
  by_cases inK : x∈saturation H K
  · obtain ⟨h,hh,near⟩ := saturation_same_class inK
    have relative : h⁻¹*x∈K.toSubgroup := QuotientGroup.eq.mp near.symm
    let t : K.toSubgroup := ⟨h⁻¹*x,relative⟩
    have missed : t∉H.subgroupOf K.toSubgroup := by
      intro bad
      have back := H.mul_mem hh (show h⁻¹*x∈H from bad)
      rw [mul_inv_cancel_left] at back
      exact outside back
    obtain ⟨J,finite,carries,omits⟩ := sep t missed
    let L := J.map K.toSubgroup.subtype
    let _ : L.FiniteIndex := ⟨by
      change (J.map K.toSubgroup.subtype).index≠0
      rw [Subgroup.index_map_subtype]
      exact Nat.mul_ne_zero finite.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=K.toSubgroup))⟩
    let N := FiniteIndexNormalSubgroup.ofSubgroup L.normalCore
    refine ⟨saturation H N,inferInstance,subgroup_le_saturation H N,?_⟩
    intro partner
    obtain ⟨z,hz,eq⟩ := saturation_same_class partner
    have nearZ : z⁻¹*x∈N.toSubgroup := QuotientGroup.eq.mp eq.symm
    obtain ⟨p,hp,read⟩ := L.normalCore_le nearZ
    change p.val=z⁻¹*x at read
    have inBoundary : h⁻¹*z∈K.toSubgroup := by
      have prod := K.toSubgroup.mul_mem relative (K.toSubgroup.inv_mem (read ▸ p.property))
      rwa [show h⁻¹*x*(z⁻¹*x)⁻¹=h⁻¹*z by group] at prod
    let q : K.toSubgroup := ⟨h⁻¹*z,inBoundary⟩
    have qJ : q∈J := carries (H.mul_mem (H.inv_mem hh) hz)
    have ident : q*p=t := by
      apply Subtype.ext
      change (h⁻¹*z)*p.val=h⁻¹*x
      rw [read]
      group
    exact omits (ident ▸ J.mul_mem qJ hp)
  · exact ⟨saturation H K,inferInstance,subgroup_le_saturation H K,inK⟩

section Marked
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WNPlane
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
omit [Group G]
variable {A T : Type} [GroupLaw A] {ev : T→A}

theorem quasiconvex_subgroups_separable_in_virtual_special_model
    (m : Marking ev) (δ : ℕ) (hyper : Rips.FourPoint (wordDistance m) δ)
    (model : VirtualFiniteSpecialModel A) : QuasiconvexSubgroupSeparability m := by
  obtain ⟨N,nspecial⟩ := model.normal_model
  let K := N.toSubgroup
  let law : GroupLaw K := WNPlane.projectLaw K
  let _ := law
  have qK : ∃ R, IsQuasiconvex m K R := by
    let H : Subgroup A := ⊤
    have qH : IsQuasiconvex m H 0 := by
      intro a _ _ i _
      exact ⟨a.v i,Subgroup.mem_top _,((wordDistance m).refl _).le⟩
    let _ := intersection_refinement_finiteIndex H K
    obtain ⟨R,close⟩ := finite_index_in_ambient_is_quasiconvex m H (inf_le_left (b:=K)) qH
    exact ⟨R,by simpa [H] using close⟩
  obtain ⟨R,covers⟩ := qK
  have inRange : IsQuasiconvex m K.subtype.range R := by simpa [Subgroup.range_subtype] using covers
  obtain ⟨B,gen,mark,J,hyp,pull⟩ := marked_geometry_of_quasiconvex_embedding m δ hyper
    K.subtype K.subtype_injective R inRange
  intro H q conv
  apply separates_of_finite_index_normal_intersection N
  let P := H.subgroupOf K
  have eq : K.subtype '' (P : Set K)=(H⊓K : Subgroup A) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · intro h
      exact ⟨⟨x,h.2⟩,h.1,rfl⟩
  let _ := intersection_refinement_finiteIndex H K
  obtain ⟨W,near⟩ := finite_index_in_ambient_is_quasiconvex m H (inf_le_left (b:=K)) conv
  obtain ⟨V,intrinsic⟩ := (pull (P : Set K)).mpr ⟨W,eq.symm ▸ near⟩
  let engine := @Electric.Combing.toGroup K law
  let claim (gr : Group K) : Prop :=
    ∀ S : @Subgroup K gr, @FiniteSpecialModel K gr →
      SetConvex (wordDistance mark) (S : Set K) V → @Separates K gr S
  have native : claim engine := by
    intro S localModel close
    exact (quasiconvex_special_subgroup mark localModel J V hyp S close).2
  have sameGroup : engine=K.toGroup := Group.ext rfl
  exact (Eq.mp (congrArg claim sameGroup) native) P nspecial intrinsic

end Marked
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.quasiconvex_subgroups_separable_in_virtual_special_model
