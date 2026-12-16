import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.ParityPeripheralFamily

/-! Compatible filling thresholds and their quotients transport
along a group equivalence that matches the peripheral families. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

noncomputable section

variable {A B J : Type} [Group A] [Group B]

theorem filling_models_transport (f : A ≃* B) (D : J → Subgroup A) (P : J → Subgroup B)
    (peripherals : ∀ j, (D j).map f.toMonoidHom = P j) (model : FillingModels D) : FillingModels P := by
  let f₀ (j : J) := (f.subgroupMap (D j)).trans (MulEquiv.subgroupCongr (peripherals j))
  obtain ⟨U,after⟩ := model
  refine ⟨fun j => (U j).comap (f₀ j).symm.toMonoidHom,?_⟩
  intro N normal finite small
  let M (j : J) := (N j).comap (f₀ j).toMonoidHom
  let _ (j : J) := normal j
  let _ (j : J) := finite j
  have below (j : J) : M j ≤ (U j).toSubgroup := by
    intro h old
    have lhs : f₀ j h ∈ (N j) := old
    have result : (f₀ j).symm (f₀ j h) ∈ (U j).toSubgroup := small j lhs
    exact (f₀ j).symm_apply_apply h ▸ result
  have match_rel : f '' raw D M = raw P N := by
    ext g
    constructor
    · rintro ⟨x,⟨j,n,rfl⟩,read⟩
      exact ⟨j,⟨f₀ j n.val,n.property⟩,read⟩
    · rintro ⟨j,n,rfl⟩
      let h := (f₀ j).symm n.val
      have read : f₀ j h = n.val := (f₀ j).apply_symm_apply n.val
      have inside : h ∈ M j := by
        change f₀ j h ∈ N j
        rw [read]
        exact n.property
      exact ⟨h.val,⟨j,⟨h,inside⟩,rfl⟩,congrArg Subtype.val read⟩
  have match_closure : (Subgroup.normalClosure (raw D M)).map f.toMonoidHom =
      Subgroup.normalClosure (raw P N) :=
    (Subgroup.map_normalClosure _ f.toMonoidHom f.surjective).trans (congrArg Subgroup.normalClosure match_rel)
  exact model_transport (QuotientGroup.congr _ _ f match_closure)
    (after M (fun _ => inferInstance) (fun _ => inferInstance) below)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Cover WellNestedWordProblem.MalnormalSpecialQuotients.Development
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable (e : G ≃* loops X o) (P : I → Subgroup G)
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)

theorem parity_peripheral_equiv (j : Label (paritySubgroup o e) P) :
    (parityPeripheral o e P j).map (parityDeckEquiv o e sy ir).toMonoidHom =
      Cover.peripheral (paritySubgroup o e) P j.1 j.2.out := by
  let B := paritySubgroup o e
  let f := parityDeckEquiv o e sy ir
  let q := j.2.out
  let _ := redLabelAction o e P
  ext b
  obtain ⟨g,rfl⟩ := f.surjective b
  have eq : f g ∈ (parityPeripheral o e P j).map f.toMonoidHom ↔ g ∈ parityPeripheral o e P j :=
    ⟨by rintro ⟨h,member,read⟩; exact f.injective read ▸ member,
      fun h => ⟨g,h,rfl⟩⟩
  refine eq.trans ?_
  change (f g).val • representative P j.1 q.out⁻¹ = representative P j.1 q.out⁻¹ ↔
    f g ∈ Cover.peripheral B P j.1 q
  rw [fixes_rep,inv_inv,mem_peripheral]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.filling_models_transport
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.parity_peripheral_equiv
