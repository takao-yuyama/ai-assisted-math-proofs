import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.CoverPeripherals
import WellNestedWordProblem.CubicalGeometry.SpecialFillingModels
import WellNestedWordProblem.CubicalGeometry.CosetPeripheralGeometry
import WNGeometryAlternatingQuasiconvex

/-! Reduce the targeted local filling theorem to a group that has an
actual finite special model, keeping the geometry in the old ambient
marked hyperbolic group. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup

/-- The required filling statement in the case of a given finite
special model, with the peripheral geometry measured in an embedding. -/
def SpecialFillingForFiniteModels : Prop :=
  ∀ {A H T J : Type} [GroupLaw A] [Group H] [Fintype J] {ev : T → A}
    (m : Marking ev) (C : ℕ), Rips.FourPoint (wordDistance m) C →
    ∀ (incl : H →* A), Function.Injective incl →
      (∃ Q, IsQuasiconvex m incl.range Q) → FiniteSpecialModel H →
      ∀ (D : J → Subgroup H), (∀ j, ∃ Q, IsQuasiconvex m ((D j).map incl) Q) →
        (∀ j k (h : H), Infinite (D j ⊓ (D k).map (MulAut.conj h).toMonoidHom : Subgroup H) →
           j = k ∧ h ∈ D j) →
        Cover.FillingModels D

namespace Cover

variable {A T J : Type} [GroupLaw A] {ev : T → A}
variable (H : Subgroup A) (B : Subgroup H) [B.Normal] (D : J → Subgroup H)

/-- The image of an induced peripheral is the intersection of the cover
with the appropriate conjugate of its original ambient image. -/
theorem map_peripheral_eq_inf (j : J) (q : H ⧸ B) :
    (peripheral B D j q).map (H.subtype.comp B.subtype) =
      B.map H.subtype ⊓ ((D j).map H.subtype).map (MulAut.conj q.out.val⁻¹).toMonoidHom := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨⟨b.val,b.property,rfl⟩,?_⟩
    let u := q.out * b.val * q.out⁻¹
    have member : u ∈ D j := (mem_peripheral B D j q b).mp hb
    refine ⟨u.val,⟨u,member,rfl⟩,?_⟩
    change q.out.val⁻¹ * (q.out.val * b.val.val * q.out.val⁻¹) * (q.out.val⁻¹)⁻¹ = b.val.val
    group
  · rintro ⟨⟨b,hb,rfl⟩,⟨x,⟨p,hp,rfl⟩,read⟩⟩
    let r : B := ⟨b,hb⟩
    have move : q.out.val * b.val * q.out.val⁻¹ = p.val := by
      change q.out.val⁻¹ * p.val * (q.out.val⁻¹)⁻¹ = b.val at read
      rw [←read]
      group
    have eq : q.out * r.val * q.out⁻¹ = p := Subtype.ext move
    exact ⟨r,(mem_peripheral B D j q r).mpr (eq.symm ▸ hp),rfl⟩

omit [B.Normal] in
theorem finite_index_image_convex [B.FiniteIndex] (m : Marking ev)
    (convex : ∃ Q, IsQuasiconvex m H Q) : ∃ Q, IsQuasiconvex m (B.map H.subtype) Q := by
  obtain ⟨Q,close⟩ := convex
  obtain ⟨R,near⟩ := finite_index_near m H B
  have subset : B.map H.subtype ≤ H := by
    intro x inside
    obtain ⟨b,_,eq⟩ := Subgroup.mem_map.mp inside
    exact eq ▸ b.property
  refine ⟨Q+R,fun a ha hb i hi => ?_⟩
  obtain ⟨p,inH,d₁⟩ := close a (subset ha) (subset hb) i hi
  obtain ⟨q,inB,d₂⟩ := near p inH
  exact ⟨q,inB,((wordDistance m).triangle (a.v i) p q).trans (Nat.add_le_add d₁ d₂)⟩

/-- The induced peripheral geometry uses only finite-index passage,
conjugation and intersection. -/
theorem induced_peripheral_convex [B.FiniteIndex] (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (core : ∃ Q, IsQuasiconvex m H Q)
    (periph : ∀ j, ∃ Q, IsQuasiconvex m ((D j).map H.subtype) Q)
    (j : J) (q : H ⧸ B) :
    ∃ Q, IsQuasiconvex m ((peripheral B D j q).map (H.subtype.comp B.subtype)) Q := by
  obtain ⟨S,qS⟩ := finite_index_image_convex H B m core
  obtain ⟨R,qR⟩ := periph j
  obtain ⟨P,qP⟩ := WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp ((D j).map H.subtype) q.out.val⁻¹ qR
  rw [map_peripheral_eq_inf]
  exact intersection m _ _ qS qP

end Cover

private theorem filling_relations_eq {H J : Type} [Group H] (D : J → Subgroup H)
    (N : (j : J) → Subgroup (D j)) :
    Cover.raw D N = ⋃ j, ((N j).map (D j).subtype : Set H) := by
  ext x
  constructor
  · rintro ⟨j,n,rfl⟩
    exact Set.mem_iUnion.mpr ⟨j,⟨n.val,n.property,rfl⟩⟩
  · intro hit
    obtain ⟨j,n,hn,rfl⟩ := Set.mem_iUnion.mp hit
    exact ⟨j,⟨n,hn⟩,rfl⟩

/-- It suffices to prove the local special-model filling step on
an actual finite special model. -/
theorem special_model_filling_of_finite_models
    (basic : SpecialFillingForFiniteModels) : SpecialModelFilling := by
  classical
  intro A T J law jFinite ev m C hyp H core model D periph almostMalnormal
  obtain ⟨cover,special⟩ := model.normal_model
  let B := cover.toSubgroup
  let _ : B.Normal := cover.isNormal'
  let _ : B.FiniteIndex := cover.isFiniteIndex'
  let incl : B →* A := H.subtype.comp B.subtype
  have injective : Function.Injective incl := H.subtype_injective.comp B.subtype_injective
  have range : incl.range = B.map H.subtype := by
    ext x
    constructor
    · rintro ⟨b,read⟩
      exact ⟨b.val,b.property,read⟩
    · rintro ⟨b,inside,read⟩
      exact ⟨⟨b,inside⟩,read⟩
  have convex : ∃ Q, IsQuasiconvex m incl.range Q := by
    rw [range]
    exact Cover.finite_index_image_convex H B m core
  let _ (j : J) : Finite (Cover.Classes B D j) := Quotient.finite _
  let K := Cover.Label B D
  let _ : Fintype K := Fintype.ofFinite K
  let lifted (j : K) := Cover.peripheral B D j.1 j.2.out
  have geometric (j : K) : ∃ Q, IsQuasiconvex m ((lifted j).map incl) Q :=
    Cover.induced_peripheral_convex H B D m C hyp core periph j.1 j.2.out
  have filling : Cover.FillingModels lifted := basic m C hyp incl injective
    convex special lifted geometric
    (Cover.reduced_almost_malnormal B D almostMalnormal)
  obtain ⟨U,afterFilling⟩ := Cover.finite_extension_models B D filling
  refine ⟨U,fun N normal finite small => ?_⟩
  let iso := QuotientGroup.quotientMulEquivOfEq
    (congrArg Subgroup.normalClosure (filling_relations_eq D N))
  exact model_transport iso (afterFilling N normal finite small)

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.induced_peripheral_convex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.special_model_filling_of_finite_models
