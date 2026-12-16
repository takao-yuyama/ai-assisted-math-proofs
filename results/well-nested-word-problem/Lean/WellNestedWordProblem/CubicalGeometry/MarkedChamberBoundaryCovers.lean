import WellNestedWordProblem.CubicalGeometry.RegularPeripheralCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualModelSubgroups
import WellNestedWordProblem.CubicalGeometry.SpecialFillingModels

/-! A quasiconvex virtually special chamber admits simultaneous
regular extensions of sufficiently deep finite boundary covers.
The ambient marking is transferred to the chamber for the
long-injectivity part of the extension. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Cover WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T I : Type} [GroupLaw G] [Fintype I] {ev : T→G}

theorem deep_covers_for_marked_chamber (fill : SpecialModelFilling)
    (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (A : Subgroup G) (R : ℕ) (qc : IsQuasiconvex m A R)
    (special : VirtualFiniteSpecialModel A) (H : I→Subgroup A)
    (boundary : ∀ i,∃ Q,IsQuasiconvex m ((H i).map A.subtype) Q)
    (almost : ∀ i j (g : A),Infinite (H i⊓(H j).map (MulAut.conj g).toMonoidHom : Subgroup A) →
      i=j ∧ g∈H i) :
    ∃ U : ∀ i,FiniteIndexNormalSubgroup (H i),∀ N : ∀ i,Subgroup (H i),
      (∀ i,(N i).Normal) → (∀ i,(N i).FiniteIndex) → (∀ i,N i≤(U i).toSubgroup) →
      ∃ K : FiniteIndexNormalSubgroup A,∀ i,K.toSubgroup.comap (H i).subtype=N i := by
  classical
  have ambientRange : IsQuasiconvex m A.subtype.range R := by
    rw [Subgroup.range_subtype]
    exact qc
  obtain ⟨S,gen,n,D,Hyp,pull⟩ :=
    marked_geometry_of_quasiconvex_embedding m δ hyp A.subtype A.subtype_injective R ambientRange
  let _ : GroupLaw A := WNPlane.projectLaw A
  have internal (i : I) : ∃ Q,SetConvex (wordDistance n) (H i : Set A) Q :=
    (pull (H i : Set A)).mpr (boundary i)
  choose bound core using internal
  let uniform := Finset.univ.sup bound
  have all (i : I) : SetConvex (wordDistance n) (H i : Set A) uniform := by
    intro path left right t inside
    obtain ⟨x,mem,close⟩ := core i path left right t inside
    exact ⟨x,mem,close.trans (Finset.le_sup (Finset.mem_univ i))⟩
  have localCovers (i : I) : FiniteTorsionCovers (H i) := by
    obtain ⟨B,qcBoundary⟩ := boundary i
    have virtual : VirtualFiniteSpecialModel ((H i).map A.subtype : Subgroup G) :=
      (quasiconvex_subgroup_rules m δ hyp).2.2.2 A ((H i).map A.subtype) R B
        (by rintro _ ⟨x,_,rfl⟩; exact x.property) qc qcBoundary special
    exact model_covers (model_transport ((H i).equivMapOfInjective A.subtype A.subtype_injective).symm virtual)
  have filling : FillingCovers H := by
    obtain ⟨U,good⟩ := fill m δ hyp A ⟨R,qc⟩ special H boundary almost
    refine ⟨U,?_⟩
    intro N hN finiteN under
    have eq : raw H N=(⋃ j,((N j).map (H j).subtype : Set A)) := by
      ext x
      constructor
      · rintro ⟨j,n,rfl⟩
        exact Set.mem_iUnion.mpr ⟨j,n.val,n.property,rfl⟩
      · intro belongs
        obtain ⟨j,h,hN,rfl⟩ := Set.mem_iUnion.mp belongs
        exact ⟨j,⟨h,hN⟩,rfl⟩
    let e := QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure eq)
    exact model_covers (model_transport e.symm (good N hN finiteN under))
  have deepen := @deep_regular_covers A S I (WNPlane.projectLaw A) inferInstance gen
  unfold IsQuasiconvex at deepen
  rw [show @Electric.Combing.toGroup A (WNPlane.projectLaw A)=(inferInstance : Group A)
    from Group.ext rfl] at deepen
  exact deepen n D uniform Hyp H all almost localCovers filling

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.deep_covers_for_marked_chamber
