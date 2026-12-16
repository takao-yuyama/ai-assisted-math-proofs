import WellNestedWordProblem.MalnormalSpecialQuotients.FourProductSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.DeckProductSeparabilityTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalWallStabilizerGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankDeckOrbits

/-! In a finite special model, the four factors used to separate
saturated wall contacts are quasiconvex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G H : Type} [Group G] [Group H]

theorem equiv_preimage_pointwise_mul (e : G≃*H) (U V : Set H) :
    (e ⁻¹' U)*(e ⁻¹' V)=e ⁻¹' (U*V) := by
  ext x
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_mul.mp h
    exact Set.mem_mul.mpr ⟨e p,hp,e q,hq,(map_mul e _ _).symm⟩
  · intro h
    obtain ⟨p,hp,q,hq,read⟩ := Set.mem_mul.mp h
    have eq : e.symm p*e.symm q=x := by rw [←map_mul,read,e.symm_apply_apply]
    exact Set.mem_mul.mpr ⟨e.symm p,by simpa only [Set.mem_preimage,e.apply_symm_apply] using hp,
      e.symm q,by simpa only [Set.mem_preimage,e.apply_symm_apply] using hq,eq⟩

theorem comap_conjugates_under_equiv (e : G≃*H) (P : Subgroup H) (a : H) :
    (P.map (MulAut.conj a).toMonoidHom).comap e.toMonoidHom=
      (P.comap e.toMonoidHom).map (MulAut.conj (e.symm a)).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨p,hp,read⟩
    have read' : a*p*a⁻¹=e x := read
    refine ⟨e.symm p,?_,?_⟩
    · change e (e.symm p)∈P
      rwa [e.apply_symm_apply]
    · change e.symm a*e.symm p*(e.symm a)⁻¹=x
      rw [←map_inv,←map_mul,←map_mul,read',e.symm_apply_apply]
  · rintro ⟨p,hp,read⟩
    have read' : e.symm a*p*(e.symm a)⁻¹=x := read
    refine ⟨e p,hp,?_⟩
    change a*e p*a⁻¹=e x
    rw [←read',map_mul,map_mul,map_inv,e.apply_symm_apply]

theorem four_subgroup_product_separable_of_preimage (e : G≃*H) (A P B Q : Subgroup H)
    (separate : SubsetSeparable
      (((A.comap e.toMonoidHom : Subgroup G) : Set G)*(((P.comap e.toMonoidHom : Subgroup G) : Set G)*
        (((B.comap e.toMonoidHom : Subgroup G) : Set G)*((Q.comap e.toMonoidHom : Subgroup G) : Set G))))) :
    SubsetSeparable ((A : Set H)*((P : Set H)*((B : Set H)*(Q : Set H)))) := by
  apply subset_separable_of_separable_preimage e
  change SubsetSeparable ((e ⁻¹' (A : Set H))*((e ⁻¹' (P : Set H))*
    ((e ⁻¹' (B : Set H))*(e ⁻¹' (Q : Set H))))) at separate
  rwa [equiv_preimage_pointwise_mul,equiv_preimage_pointwise_mul,equiv_preimage_pointwise_mul] at separate

end

namespace ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L→L→Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTProtectedWallSeparability : MulAction (loops X o) (sites X o) := Development.deck X o

theorem native_carrier_group_quasiconvex
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (A : Set (sites X o)) (cvA : Convex (metric X o) A) (live : A.Nonempty)
    (P : Subgroup (loops X o)) (bank : HasOrbitBank P A) :
    ∃ R, IsQuasiconvex m (P.comap e.toMonoidHom) R := by
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  let _ := markedDeckAction X o e
  have known := (orbit_bank_of_equiv_preimage e P u).trans read
  exact quasiconvex_of_finite_convex_orbit_bank X o e m C K hyp geo (P.comap e.toMonoidHom) u
    (known.symm ▸ live) (known.symm ▸ cvA)

include e in
theorem four_subgroups_of_mixed_wall_contacts_separable
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A B : Set (sites X o)) (cvA : Convex (metric X o) A) (cvB : Convex (metric X o) B)
    (liveA : A.Nonempty) (liveB : B.Nonempty)
    (bankA : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (bankB : HasOrbitBank (MulAction.stabilizer (loops X o) B) B)
    (N : Subgroup (loops X o)) [N.FiniteIndex] {a b : L}
    (u : DevelopedEdge X o a) (v : DevelopedEdge X o b) (x y z : loops X o) :
    SubsetSeparable
      (((MulAction.stabilizer (loops X o) u.physicalWall⊓N.normalCore).map (MulAut.conj x).toMonoidHom :
        Set (loops X o))*
        (((MulAction.stabilizer (loops X o) A⊓N⊓N.normalCore : Subgroup (loops X o)) : Set (loops X o))*
        (((MulAction.stabilizer (loops X o) v.physicalWall⊓N.normalCore).map (MulAut.conj y).toMonoidHom :
          Set (loops X o))*
        ((MulAction.stabilizer (loops X o) B⊓N.normalCore).map (MulAut.conj z).toMonoidHom :
          Set (loops X o))))) := by
  let P := MulAction.stabilizer (loops X o) A
  let Q := MulAction.stabilizer (loops X o) B
  let U := MulAction.stabilizer (loops X o) u.physicalWall
  let V' := MulAction.stabilizer (loops X o) v.physicalWall
  let D := N.normalCore
  have absorb : P⊓N⊓D=P⊓D := by rw [inf_assoc,inf_eq_right.mpr N.normalCore_le]
  change SubsetSeparable
    (((U⊓D).map (MulAut.conj x).toMonoidHom : Set (loops X o))*
      (((P⊓N⊓D : Subgroup (loops X o)) : Set (loops X o))*
        (((V'⊓D).map (MulAut.conj y).toMonoidHom : Set (loops X o))*
          ((Q⊓D).map (MulAut.conj z).toMonoidHom : Set (loops X o)))))
  rw [absorb]
  apply four_subgroup_product_separable_of_preimage e
  rw [comap_conjugates_under_equiv,comap_conjugates_under_equiv,comap_conjugates_under_equiv]
  let P₁ := P.comap e.toMonoidHom
  let Q₁ := Q.comap e.toMonoidHom
  let U₁ := U.comap e.toMonoidHom
  let V₁ := V'.comap e.toMonoidHom
  let D₁ := D.comap e.toMonoidHom
  let _ := intersection_refinement_finiteIndex P₁ D₁
  let _ := intersection_refinement_finiteIndex Q₁ D₁
  let _ := intersection_refinement_finiteIndex U₁ D₁
  let _ := intersection_refinement_finiteIndex V₁ D₁
  obtain ⟨_,p₁⟩ := native_carrier_group_quasiconvex X o e m C K hyp geo A cvA liveA P bankA
  obtain ⟨_,q₁⟩ := native_carrier_group_quasiconvex X o e m C K hyp geo B cvB liveB Q bankB
  obtain ⟨_,u₁⟩ := physical_wall_stabilizer_quasiconvex X o e m C hyp a (QuotientGroup.mk u.initial.val) u.initial rfl
  obtain ⟨_,v₁⟩ := physical_wall_stabilizer_quasiconvex X o e m C hyp b (QuotientGroup.mk v.initial.val) v.initial rfl
  obtain ⟨_,p⟩ := finite_index_in_ambient_is_quasiconvex m P₁ (inf_le_left (b := D₁)) p₁
  obtain ⟨_,q⟩ := finite_index_in_ambient_is_quasiconvex m Q₁ (inf_le_left (b := D₁)) q₁
  obtain ⟨_,u'⟩ := finite_index_in_ambient_is_quasiconvex m U₁ (inf_le_left (b := D₁)) u₁
  obtain ⟨_,v'⟩ := finite_index_in_ambient_is_quasiconvex m V₁ (inf_le_left (b := D₁)) v₁
  let model : FiniteSpecialModel G := ⟨L,V,inferInstance,inferInstance,E,symm,ir,X,o,⟨e⟩⟩
  exact four_product_separable_in_special_group m C hyp model _ _ _ _
    (conjugate_subgroup m C hyp _ u' (e.symm x)) p
    (conjugate_subgroup m C hyp _ v' (e.symm y)) (conjugate_subgroup m C hyp _ q (e.symm z))

include e in
theorem four_subgroups_of_protected_wall_contacts_separable
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cvA : Convex (metric X o) A) (live : A.Nonempty)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (N : Subgroup (loops X o)) [N.FiniteIndex] {a b : L}
    (u : DevelopedEdge X o a) (v : DevelopedEdge X o b) (x y z : loops X o) :
    SubsetSeparable
      (((MulAction.stabilizer (loops X o) u.physicalWall⊓N.normalCore).map (MulAut.conj x).toMonoidHom :
        Set (loops X o))*
        (((MulAction.stabilizer (loops X o) A⊓N⊓N.normalCore : Subgroup (loops X o)) : Set (loops X o))*
        (((MulAction.stabilizer (loops X o) v.physicalWall⊓N.normalCore).map (MulAut.conj y).toMonoidHom :
          Set (loops X o))*
        ((MulAction.stabilizer (loops X o) A⊓N.normalCore).map (MulAut.conj z).toMonoidHom :
          Set (loops X o))))) := by
  exact four_subgroups_of_mixed_wall_contacts_separable X o e m C K hyp geo symm ir
    A A cvA cvA live live bank bank N u v x y z

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.four_subgroups_of_protected_wall_contacts_separable
