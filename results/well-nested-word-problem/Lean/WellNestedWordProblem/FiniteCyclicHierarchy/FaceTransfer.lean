import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Track triangle orbits when passing to one component. Faces sent to
that component form an invariant subtype for its stabilizer. Faces in
the subtype that were translates under the original group already are
translates under the stabilizer. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

structure FaceTransfer (G : Type) [Group G] (H : Subgroup G) (X Y : Type)
    [MulAction G X] [MulAction H Y] where
  eligible : Set X
  stays : ∀ (h : H) x, x ∈ eligible → (h : G) • x ∈ eligible
  transport : ∀ (g : G) x, x ∈ eligible → g • x ∈ eligible → g ∈ H
  image : eligible → Y
  onto : Function.Surjective image
  equivariant : ∀ (h : H) (x : eligible), image ⟨(h : G) • x.val, stays h x.val x.property⟩ = h • image x

namespace FaceTransfer

variable {G X Y : Type} [Group G] {H : Subgroup G} [MulAction G X] [MulAction H Y]
variable (F : FaceTransfer G H X Y)

@[instance_reducible] def domainAction : MulAction H F.eligible where
  smul h x := ⟨(h : G) • x.val, F.stays h x.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul (g : G) (h : G) x.val)

abbrev Parent := MulAction.orbitRel.Quotient G X
abbrev Child := MulAction.orbitRel.Quotient H Y

def Middle : Type :=
  let _ := F.domainAction
  MulAction.orbitRel.Quotient H F.eligible

def intoParent : F.Middle → Parent (G := G) (X := X) := by
  let _ := F.domainAction
  refine Quotient.lift (fun x : F.eligible => ⟦x.val⟧) ?_
  intro x y same
  obtain ⟨h, moves⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp same)
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨h.val, congrArg Subtype.val moves⟩))

def intoChild : F.Middle → Child (H := H) (Y := Y) := by
  let _ := F.domainAction
  refine Quotient.lift (fun x : F.eligible => ⟦F.image x⟧) ?_
  intro x y same
  obtain ⟨h, moves⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp same)
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨h, (F.equivariant h y).symm.trans (congrArg F.image moves)⟩))

theorem intoParent_injective : Function.Injective F.intoParent := by
  let _ := F.domainAction
  intro a b eq
  induction a, b using Quotient.inductionOn₂ with
  | _ x y =>
    change (⟦x.val⟧ : Parent (G := G) (X := X)) = ⟦y.val⟧ at eq
    obtain ⟨g, moves⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact eq))
    let h : H := ⟨g, F.transport g y.val y.property (moves.symm ▸ x.property)⟩
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨h, Subtype.ext moves⟩))

theorem intoChild_surjective : Function.Surjective F.intoChild := by
  intro c
  induction c using Quotient.inductionOn with
  | _ y =>
    obtain ⟨x, rfl⟩ := F.onto y
    exact ⟨⟦x⟧, rfl⟩

include F in
theorem finite_child [Finite (Parent (G := G) (X := X))] : Finite (Child (H := H) (Y := Y)) := by
  let _ := Finite.of_injective F.intoParent F.intoParent_injective
  exact Finite.of_surjective F.intoChild F.intoChild_surjective

include F in
theorem card_le [Finite (Parent (G := G) (X := X))] :
    Nat.card (Child (H := H) (Y := Y)) ≤ Nat.card (Parent (G := G) (X := X)) := by
  let _ := Finite.of_injective F.intoParent F.intoParent_injective
  exact (Nat.card_le_card_of_surjective _ F.intoChild_surjective).trans
    (Nat.card_le_card_of_injective _ F.intoParent_injective)

/-- Equality of orbit counts forces every parent orbit to reach the
chosen child and every child orbit to come from exactly one parent orbit. -/
theorem bijective_maps_of_card_eq [Finite (Parent (G := G) (X := X))]
    (eq : Nat.card (Child (H := H) (Y := Y)) = Nat.card (Parent (G := G) (X := X))) :
    Function.Bijective F.intoParent ∧ Function.Bijective F.intoChild := by
  let _ := Finite.of_injective F.intoParent F.intoParent_injective
  let _ := F.finite_child
  have lower := Nat.card_le_card_of_surjective _ F.intoChild_surjective
  have upper := Nat.card_le_card_of_injective _ F.intoParent_injective
  have incoming : Nat.card (Parent (G := G) (X := X)) ≤ Nat.card F.Middle := by rwa [← eq]
  have outgoing : Nat.card F.Middle ≤ Nat.card (Child (H := H) (Y := Y)) := by rwa [eq]
  exact ⟨F.intoParent_injective.bijective_of_nat_card_le incoming,
    F.intoChild_surjective.bijective_of_nat_card_le outgoing⟩

/-- When the new action is free, distinct actual faces cannot be merged
in a transition that preserves the orbit count. -/
theorem image_bijective_of_card_eq [Finite (Parent (G := G) (X := X))]
    (eq : Nat.card (Child (H := H) (Y := Y)) = Nat.card (Parent (G := G) (X := X)))
    (free : ∀ h : H, ∀ y : Y, h • y = y → h = 1) : Function.Bijective F.image := by
  let _ := F.domainAction
  refine ⟨fun x y same => ?_, F.onto⟩
  have orbits : (⟦x⟧ : F.Middle) = ⟦y⟧ :=
    (F.bijective_maps_of_card_eq eq).2.injective
      (show (⟦F.image x⟧ : Child (H := H) (Y := Y)) = ⟦F.image y⟧ from congrArg _ same)
  obtain ⟨h, moves⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact orbits))
  have fixed : h • F.image y = F.image y :=
    (F.equivariant h y).symm.trans ((congrArg F.image moves).trans same)
  simpa only [free h _ fixed, one_smul] using moves.symm

end FaceTransfer
end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer.image_bijective_of_card_eq
