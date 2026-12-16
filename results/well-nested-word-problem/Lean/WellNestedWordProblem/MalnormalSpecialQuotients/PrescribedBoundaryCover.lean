import WellNestedWordProblem.MalnormalSpecialQuotients.ParabolicRetracts
import WellNestedWordProblem.MalnormalSpecialQuotients.ProtectedWallSeparability

/-! A virtual retraction extends an arbitrary prescribed finite
boundary cover, without shrinking its intersection with the boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G : Type} [Group G]

theorem finite_cover_with_prescribed_retract_intersection
    (P Q : Subgroup G) [Q.FiniteIndex] (retract : VirtualRetract P)
    (T : Subgroup P) [T.FiniteIndex] (small : T≤Q.comap P.subtype) :
    ∃ S : Subgroup G, S.FiniteIndex ∧ S≤Q ∧ S.comap P.subtype=T := by
  obtain ⟨K,finite,sub,r,fix⟩ := retract
  let _ : K.FiniteIndex := finite
  let W := T.comap r
  let V := W.map K.subtype
  let _ : W.FiniteIndex := inferInstanceAs (T.comap r).FiniteIndex
  let _ : V.FiniteIndex := ⟨by
    change (W.map K.subtype).index≠0
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=W))
      (Subgroup.FiniteIndex.index_ne_zero (H:=K))⟩
  refine ⟨Q⊓V,inferInstance,inf_le_left,?_⟩
  ext h
  constructor
  · rintro ⟨_,z,read,eq⟩
    have same : z=Subgroup.inclusion sub h := Subtype.ext eq
    change r z∈T at read
    rwa [same,fix] at read
  · intro hh
    refine ⟨small hh,Subgroup.inclusion sub h,?_,rfl⟩
    change r (Subgroup.inclusion sub h)∈T
    rwa [fix]

namespace ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T L V : Type} [GroupLaw G] [Fintype L] [Finite V] {E : L→L→Prop} {ev : T→G}
variable (X : Local E V) (o : V) (e : G≃*loops X o)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPrescribedBoundaryCover : MulAction (loops X o) (sites X o) := Development.deck X o

include e in
theorem convex_native_carrier_virtual_retract
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A) (live : A.Nonempty)
    (P : Subgroup (loops X o)) (bank : HasOrbitBank P A) : VirtualRetract P := by
  let H := P.comap e.toMonoidHom
  let j := (loops X o).subtype
  let φ := inclusion X o e
  have same : H.map φ=P.map j := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have member : e (e.symm z)∈P := by rwa [e.apply_symm_apply]
      exact ⟨e.symm z,member,congrArg j (e.apply_symm_apply z)⟩
  obtain ⟨Q,convex⟩ := native_carrier_group_quasiconvex X o e m C K hyp geo A cv live P bank
  obtain ⟨_,_,construct⟩ := local_peripherals m X o e ir C hyp
  obtain ⟨_,_,D,finite,p,_,read,_⟩ := construct H Q convex
  let _ : Finite D.W := finite
  have retract' : VirtualRetract (P.map j) := by
    rw [←same,←read]
    exact virtual_retract D.Y p
  let u := P.equivMapOfInjective j (loops X o).subtype_injective
  exact VirtualRetract.pull P _ j u.symm
    (fun x => congrArg Subtype.val (u.apply_symm_apply x)) retract'

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_cover_with_prescribed_retract_intersection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.convex_native_carrier_virtual_retract
