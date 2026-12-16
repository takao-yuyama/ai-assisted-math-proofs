import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexLocalModel
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexIntrinsic
import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.TreeCoverAction

/-! A quasiconvex subgroup inherits virtual specialness, also
when both groups are described inside a separate hyperbolic marking. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WNPlane
attribute [local instance] Electric.Combing.toGroup
noncomputable section

private theorem special_model_subgroup_projected {A U : Type} [grp : Group A] {gen : U → A} :
    letI := @WNPlane.projectLaw A grp
    ∀ (n : Marking gen) (C R : ℕ), Rips.FourPoint (wordDistance n) C →
      FiniteSpecialModel A → ∀ H : Subgroup A, SetConvex (wordDistance n) (H : Set A) R → FiniteSpecialModel H := by
  let law := @WNPlane.projectLaw A grp
  let _ : GroupLaw A := law
  let statement (gr : Group A) :=
    letI := gr
    ∀ (n : Marking gen) (C R : ℕ), Rips.FourPoint (wordDistance n) C →
      FiniteSpecialModel A → ∀ H : Subgroup A, SetConvex (wordDistance n) (H : Set A) R → FiniteSpecialModel H
  have on_marks : statement (@Electric.Combing.toGroup A law) := by
    let _ : Group A := @Electric.Combing.toGroup A law
    intro n C R hyper model H near
    exact (quasiconvex_special_subgroup n model C R hyper H near).1
  exact (congrArg statement (show @Electric.Combing.toGroup A law = grp from Group.ext rfl)).mp on_marks

set_option maxHeartbeats 1400000 in
theorem virtual_model_of_quasiconvex_subgroup {G T : Type} [GroupLaw G] {ev : T → G}
    (m : Marking ev) (C R : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (model : VirtualFiniteSpecialModel G) (H : Subgroup G) (qc : IsQuasiconvex m H R) :
    VirtualFiniteSpecialModel H := by
  obtain ⟨cover,special⟩ := model.normal_model
  let B := cover.toSubgroup
  let _ : B.FiniteIndex := cover.isFiniteIndex'
  let _ : GroupLaw B := WNPlane.projectLaw B
  obtain ⟨U,gen,n,K,hyper,pull⟩ := finite_index_marking m B C hyp
  obtain ⟨S,qB⟩ := finite_index_quasiconvex m B
  obtain ⟨Q,q⟩ := intersection m _ _ qB qc
  let D := H.subgroupOf B
  let K' := B.subgroupOf H
  have eq : Subtype.val '' (D : Set B) = (B ⊓ H : Subgroup G) := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  obtain ⟨s,near⟩ := pull (D : Set B) Q (eq.symm ▸ q)
  have model' := special_model_subgroup_projected (A := B) n K s hyper special D near
  obtain ⟨L,V,finiteL,finiteV,E,symm,ir,X,o,⟨e⟩⟩ := model'
  exact ⟨K',inferInstance,L,V,finiteL,finiteV,E,symm,ir,X,o,⟨(Cover.swapSubgroupOf B H).symm.trans e⟩⟩

private theorem projected_virtual_model_of_quasiconvex_subgroup {G T : Type} [grp : Group G] {ev : T → G} :
    letI := @WNPlane.projectLaw G grp
    ∀ (m : Marking ev) (C R : ℕ), Rips.FourPoint (wordDistance m) C →
      VirtualFiniteSpecialModel G → ∀ H : Subgroup G,
        SetConvex (wordDistance m) (H : Set G) R → VirtualFiniteSpecialModel H := by
  let law := @WNPlane.projectLaw G grp
  let _ : GroupLaw G := law
  let statement (g : Group G) : Prop :=
    letI := g
    ∀ (m : Marking ev) (C R : ℕ), Rips.FourPoint (wordDistance m) C →
      VirtualFiniteSpecialModel G → ∀ H : Subgroup G,
        SetConvex (wordDistance m) (H : Set G) R → VirtualFiniteSpecialModel H
  have native : statement (@Electric.Combing.toGroup G law) := by
    let _ : Group G := @Electric.Combing.toGroup G law
    intro m C R hyp model H near
    exact virtual_model_of_quasiconvex_subgroup m C R hyp model H near
  exact (congrArg statement (show @Electric.Combing.toGroup G law = grp from Group.ext rfl)).mp native

set_option maxHeartbeats 1600000 in
theorem virtual_model_of_quasiconvex_inclusion {G T : Type} [GroupLaw G] {ev : T → G}
    (m : Marking ev) (C Q R : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (H D : Subgroup G) (contained : D ≤ H)
    (qh : IsQuasiconvex m H Q) (qd : IsQuasiconvex m D R) (model : VirtualFiniteSpecialModel H) :
    VirtualFiniteSpecialModel D := by
  let _ : GroupLaw H := WNPlane.projectLaw H
  let i := H.subtype
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr (finite_generators m H Q qh)
  obtain ⟨U,gen,⟨mark⟩⟩ := fg_marking H
  let n := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  have range : i.range = H := Subgroup.range_subtype _
  obtain ⟨K,hyper,pull⟩ := intrinsic_geometry_of_quasiconvex_range m n i H.subtype_injective C Q hyp (range.symm ▸ qh)
  let F := D.subgroupOf H
  have values : H.subtype '' (F : Set H) = D := by
    ext g
    exact ⟨by rintro ⟨h,hh,rfl⟩; exact hh,fun h => ⟨⟨g,contained h⟩,h,rfl⟩⟩
  obtain ⟨S,near⟩ := pull (F : Set H) R (values.symm ▸ qd)
  have local_model := projected_virtual_model_of_quasiconvex_subgroup (G := H) n K S hyper model F near
  let eq : F ≃* D :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,contained x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact model_transport eq local_model

theorem quasiconvex_subgroup_rules {G T : Type} [grp : Group G] {ev : T → G} :
    letI := @WNPlane.projectLaw G grp
    ∀ (m : Marking ev) (C : ℕ), Rips.FourPoint (wordDistance m) C →
      (∀ H : Subgroup G, H.FiniteIndex → ∃ R, SetConvex (wordDistance m) (H : Set G) R) ∧
      (∀ (H D : Subgroup G) (Q R : ℕ), SetConvex (wordDistance m) (H : Set G) Q →
        SetConvex (wordDistance m) (D : Set G) R →
        ∃ S, SetConvex (wordDistance m) ((H ⊓ D : Subgroup G) : Set G) S) ∧
      (∀ (H : Subgroup G) (g : G) (Q : ℕ), SetConvex (wordDistance m) (H : Set G) Q →
        ∃ R, SetConvex (wordDistance m) (H.map (MulAut.conj g).toMonoidHom : Set G) R) ∧
      ∀ (H D : Subgroup G) (Q R : ℕ), D ≤ H →
        SetConvex (wordDistance m) (H : Set G) Q → SetConvex (wordDistance m) (D : Set G) R →
        VirtualFiniteSpecialModel H → VirtualFiniteSpecialModel D := by
  let law := @WNPlane.projectLaw G grp
  let _ : GroupLaw G := law
  let statement (engine : Group G) : Prop :=
    letI := engine
    ∀ (m : Marking ev) (C : ℕ), Rips.FourPoint (wordDistance m) C →
      (∀ H : Subgroup G, H.FiniteIndex → ∃ R, SetConvex (wordDistance m) (H : Set G) R) ∧
      (∀ (H D : Subgroup G) (Q R : ℕ), SetConvex (wordDistance m) (H : Set G) Q →
        SetConvex (wordDistance m) (D : Set G) R →
        ∃ S, SetConvex (wordDistance m) ((H ⊓ D : Subgroup G) : Set G) S) ∧
      (∀ (H : Subgroup G) (g : G) (Q : ℕ), SetConvex (wordDistance m) (H : Set G) Q →
        ∃ R, SetConvex (wordDistance m) (H.map (MulAut.conj g).toMonoidHom : Set G) R) ∧
      ∀ (H D : Subgroup G) (Q R : ℕ), D ≤ H →
        SetConvex (wordDistance m) (H : Set G) Q → SetConvex (wordDistance m) (D : Set G) R →
        VirtualFiniteSpecialModel H → VirtualFiniteSpecialModel D
  have native : statement (@Electric.Combing.toGroup G law) := by
    let _ : Group G := @Electric.Combing.toGroup G law
    intro m C hyp
    refine ⟨?_,?_,?_,?_⟩
    · intro H index
      let _ := index
      exact finite_index_quasiconvex m H
    · intro H D Q R qh qd
      exact intersection m H D qh qd
    · intro H g Q qh
      exact WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp H g qh
    · intro H D Q R contained qh qd model
      exact virtual_model_of_quasiconvex_inclusion m C Q R hyp H D contained qh qd model
  exact (congrArg statement (show @Electric.Combing.toGroup G law = grp from Group.ext rfl)).mp native

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.virtual_model_of_quasiconvex_subgroup
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.virtual_model_of_quasiconvex_inclusion
