import WellNestedWordProblem.MalnormalSpecialQuotients.ExactEdgeVertexCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualSpecialSeparability
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexIntrinsic
import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings

/-! A pair of quasiconvex embeddings into virtually special groups
admits two finite special covers inducing the same edge subgroup.
That subgroup itself admits a finite special model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {H L R U V : Type} [Group H] [GroupLaw L] [GroupLaw R]
variable {evL : U→L} {evR : V→R}

structure SynchronizedSpecialIncidences
    (mL : Marking evL) (mR : Marking evR) (f : H→*L) (g : H→*R) where
  edge : Subgroup H
  edgeIndex : edge.FiniteIndex
  edgeModel : FiniteSpecialModel edge
  left : Subgroup L
  leftIndex : left.FiniteIndex
  leftModel : FiniteSpecialModel left
  leftTrace : left.comap f=edge
  leftNear : ∃ Q,IsQuasiconvex mL (edge.map f) Q
  right : Subgroup R
  rightIndex : right.FiniteIndex
  rightModel : FiniteSpecialModel right
  rightTrace : right.comap g=edge
  rightNear : ∃ Q,IsQuasiconvex mR (edge.map g) Q

private theorem edge_image_quasiconvex (m : Marking evL) (f : H→*L) (K : Subgroup H)
    [K.FiniteIndex] (near : ∃ Q,IsQuasiconvex m f.range Q) :
    ∃ Q,IsQuasiconvex m (K.map f) Q := by
  obtain ⟨Q,convex⟩ := near
  have within : K.map f≤f.range := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have eq : (K.map f).subgroupOf f.range=K.map f.rangeRestrict := by
    ext x
    constructor
    · rintro ⟨k,hk,read⟩
      exact ⟨k,hk,Subtype.ext read⟩
    · rintro ⟨k,hk,read⟩
      exact ⟨k,hk,congrArg Subtype.val read⟩
  let _ : ((K.map f).subgroupOf f.range).FiniteIndex :=
    eq.symm ▸ Subgroup.FiniteIndex.map_of_surjective K f.rangeRestrict_surjective
  exact finite_index_in_ambient_is_quasiconvex m f.range within convex

theorem special_model_of_quasiconvex_edge_in_special_cover
    (m : Marking evL) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (P : Subgroup L) [P.FiniteIndex] (model : FiniteSpecialModel P)
    (f : H→*L) (inj : Function.Injective f)
    (K : Subgroup H) (inc : K.map f≤P) (near : ∃ Q,IsQuasiconvex m (K.map f) Q) :
    FiniteSpecialModel K := by
  let _ := WNPlane.projectLaw P
  obtain ⟨_,_,mark,J,hyper,pull⟩ := finite_index_marking m P C hyp
  let S := (K.map f).subgroupOf P
  have image : Subtype.val '' (S : Set P)=(K.map f : Set L) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro h
      exact ⟨⟨x,inc h⟩,h,rfl⟩
  obtain ⟨Q,q⟩ := near
  obtain ⟨B,convex⟩ := pull (S : Set P) Q (image.symm ▸ q)
  let engine := @Electric.Combing.toGroup P (WNPlane.projectLaw P)
  let claim (gr : Group P) : Prop :=
    ∀ J : @Subgroup P gr, @FiniteSpecialModel P gr →
      SetConvex (wordDistance mark) (J : Set P) B → @FiniteSpecialModel J J.toGroup
  have prove : claim engine := by
    intro J special close
    exact (quasiconvex_special_subgroup mark special _ B hyper J close).1
  have same : engine=P.toGroup := Group.ext rfl
  have small := (Eq.mp (congrArg claim same) prove) S model convex
  let pair := (K.equivMapOfInjective f inj).trans (Subgroup.subgroupOfEquivOfLe inc).symm
  obtain ⟨A,W,finA,finW,E,sym,ir,X,o,⟨e⟩⟩ := small
  exact ⟨A,W,finA,finW,E,sym,ir,X,o,⟨pair.trans e⟩⟩

set_option maxHeartbeats 1200000 in
theorem synchronized_special_incidences
    (mL : Marking evL) (CL : ℕ) (hypL : Rips.FourPoint (wordDistance mL) CL)
    (mR : Marking evR) (CR : ℕ) (hypR : Rips.FourPoint (wordDistance mR) CR)
    (f : H→*L) (injL : Function.Injective f) (nearL : ∃ Q,IsQuasiconvex mL f.range Q)
    (g : H→*R) (injR : Function.Injective g) (nearR : ∃ Q,IsQuasiconvex mR g.range Q)
    (modelL : VirtualFiniteSpecialModel L) (modelR : VirtualFiniteSpecialModel R) :
    Nonempty (SynchronizedSpecialIncidences mL mR f g) := by
  obtain ⟨P,hP⟩ := modelL.normal_model
  obtain ⟨Q,hQ⟩ := modelR.normal_model
  let K := P.toSubgroup.comap f ⊓ Q.toSubgroup.comap g
  let _ : K.FiniteIndex := inferInstanceAs
    (P.toSubgroup.comap f ⊓ Q.toSubgroup.comap g).FiniteIndex
  have left : K.map f≤P.toSubgroup := Subgroup.map_le_iff_le_comap.mpr inf_le_left
  have right : K.map g≤Q.toSubgroup := Subgroup.map_le_iff_le_comap.mpr inf_le_right
  obtain ⟨l,ql⟩ := edge_image_quasiconvex mL f K nearL
  obtain ⟨r,qr⟩ := edge_image_quasiconvex mR g K nearR
  have sepL := quasiconvex_subgroups_separable_in_virtual_special_model mL CL hypL modelL _ l ql
  have sepR := quasiconvex_subgroups_separable_in_virtual_special_model mR CR hypR modelR _ r qr
  obtain ⟨D,idxD,mD,traceD⟩ := special_finite_index_subgroup_with_exact_edge_trace P hP f injL K left
    (separate_subgroup_as_set _ sepL)
  obtain ⟨F,idxF,mF,traceF⟩ := special_finite_index_subgroup_with_exact_edge_trace Q hQ g injR K right
    (separate_subgroup_as_set _ sepR)
  have small := special_model_of_quasiconvex_edge_in_special_cover mL CL hypL P.toSubgroup hP f injL K left ⟨l,ql⟩
  exact ⟨⟨K,inferInstance,small,D,idxD,mD,traceD,⟨l,ql⟩,F,idxF,mF,traceF,⟨r,qr⟩⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.synchronized_special_incidences
