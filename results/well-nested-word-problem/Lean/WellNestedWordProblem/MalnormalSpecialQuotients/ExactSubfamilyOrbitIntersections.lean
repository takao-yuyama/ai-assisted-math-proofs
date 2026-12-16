import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedSubfamilyRestriction
import WellNestedWordProblem.MalnormalSpecialQuotients.PreservedCarrierIntersection

/-! Algebra of exact based intersections used by the induction
on the number of carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W]

def ExactOrbitIntersections (K : Subgroup G) (B : I→Set W) : Prop :=
  letI := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  ∀ J : Set I, carrierIntersection (fun i => z '' B i) J=z '' carrierIntersection B J

def ExactOrbitIntersectionsAlong (K : Subgroup G) (C : Set W) (B : I→Set W) : Prop :=
  letI := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  ∀ J : Set I, z '' C∩carrierIntersection (fun i => z '' B i) J=z '' (C∩carrierIntersection B J)

theorem ExactOrbitIntersectionsAlong.refine
    {K H : Subgroup G} {C : Set W} {B : I→Set W}
    (h : ExactOrbitIntersectionsAlong K C B) (below : H≤K) (keep : MulAction.stabilizer G C⊓K≤H)
    (embed : ∀ g∈K, ∀ x∈C, g • x∈C → g∈MulAction.stabilizer G C) :
    ExactOrbitIntersectionsAlong H C B := by
  let _ := MulAction.compHom W K.subtype
  let _ := MulAction.compHom W H.subtype
  let q := vertex (V := W) K
  let r := vertex (V := W) H
  change ∀ J : Set I, r '' C∩(⋂ j : J, r '' B j.val)=r '' (C∩⋂ j : J, B j.val)
  intro J
  exact exact_intersection_after_refining_with_carrier K H below C
    (fun j : J => B j.val) keep embed (h J)

theorem ExactOrbitIntersectionsAlong.intersect_with_head
    {K : Subgroup G} {C : Set W} {B : I→Set W}
    (h : ExactOrbitIntersectionsAlong K C B) {J : Type} (head : I) (f : J→I) :
    ExactOrbitIntersectionsAlong K C (fun j => B head∩B (f j)) := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  intro S
  change z '' C∩(⋂ j : S, z '' (B head∩B (f j.val)))=z '' (C∩⋂ j : S, B head∩B (f j.val))
  by_cases live : S.Nonempty
  · apply Set.Subset.antisymm
    · rintro x ⟨hC,all⟩
      obtain ⟨j,hj⟩ := live
      have headImage : x∈z '' B head := Set.image_mono Set.inter_subset_left
        (Set.mem_iInter.mp all ⟨j,hj⟩)
      have reached : x∈z '' C∩carrierIntersection (fun i => z '' B i) (insert head (f '' S)) := by
        refine ⟨hC,Set.mem_iInter.mpr ?_⟩
        intro k
        rcases Set.mem_insert_iff.mp k.property with same|other
        · rw [same]
          exact headImage
        · obtain ⟨l,hl,read⟩ := other
          rw [←read]
          exact Set.image_mono Set.inter_subset_right (Set.mem_iInter.mp all ⟨l,hl⟩)
      have into := h (insert head (f '' S))
      change z '' C∩carrierIntersection (fun i => z '' B i) (insert head (f '' S))=
        z '' (C∩carrierIntersection B (insert head (f '' S))) at into
      rw [into,←carrier_intersection_of_added_head f B head S ⟨j,hj⟩] at reached
      exact reached
    · rintro _ ⟨x,⟨hxC,hxAll⟩,rfl⟩
      exact ⟨⟨x,hxC,rfl⟩,Set.mem_iInter.mpr (fun j => ⟨x,Set.mem_iInter.mp hxAll j,rfl⟩)⟩
  · have empty₁ : (⋂ j : S, z '' (B head∩B (f j.val)))=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iInter.mpr (fun j => (live ⟨j.val,j.property⟩).elim)
    have empty₂ : (⋂ j : S, B head∩B (f j.val))=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iInter.mpr (fun j => (live ⟨j.val,j.property⟩).elim)
    rw [empty₁,empty₂,Set.inter_univ,Set.inter_univ]

theorem exact_orbit_intersections_refine_inside_fixed_carrier
    {K H : Subgroup G} {C : Set W} {B : I→Set W}
    (h : ExactOrbitIntersections K B) (below : H≤K) (keep : MulAction.stabilizer G C⊓K≤H)
    (embed : ∀ g∈K, ∀ x∈C, g • x∈C → g∈MulAction.stabilizer G C)
    (within : ∀ i, B i⊆C) : ExactOrbitIntersections H B := by
  let _ := MulAction.compHom W K.subtype
  let _ := MulAction.compHom W H.subtype
  let q := vertex (V := W) K
  let z := vertex (V := W) H
  have exactRel : ExactOrbitIntersectionsAlong H C B := by
    apply ExactOrbitIntersectionsAlong.refine (K := K) _ below keep embed
    intro J
    change q '' C∩carrierIntersection (fun i => q '' B i) J=q '' (C∩carrierIntersection B J)
    rw [h J]
    by_cases occupied : J.Nonempty
    · obtain ⟨j,hj⟩ := occupied
      have inC : carrierIntersection B J⊆C := fun x hx => within j (Set.mem_iInter.mp hx ⟨j,hj⟩)
      rw [Set.inter_eq_right.mpr (Set.image_mono inC),Set.inter_eq_right.mpr inC]
    · have empty : carrierIntersection B J=Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        exact Set.mem_iInter.mpr (fun j => (occupied ⟨j.val,j.property⟩).elim)
      have whole : q '' (Set.univ : Set W)=Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨y,rfl⟩ := (show Function.Surjective q from Quotient.mk_surjective) x
        exact ⟨y,Set.mem_univ _,rfl⟩
      rw [empty,whole,Set.inter_univ,Set.inter_univ]
  intro J
  change carrierIntersection (fun i => z '' B i) J=z '' carrierIntersection B J
  by_cases live : J.Nonempty
  · obtain ⟨j,hj⟩ := live
    have left : carrierIntersection (fun i => z '' B i) J⊆z '' C :=
      fun _ hx => Set.image_mono (within j) (Set.mem_iInter.mp hx ⟨j,hj⟩)
    have right : carrierIntersection B J⊆C := fun _ hx => within j (Set.mem_iInter.mp hx ⟨j,hj⟩)
    have eq := exactRel J
    change z '' C∩carrierIntersection (fun i => z '' B i) J=z '' (C∩carrierIntersection B J) at eq
    rwa [Set.inter_eq_right.mpr left,Set.inter_eq_right.mpr right] at eq
  · have empty (A : I→Set W) : carrierIntersection A J=Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      exact Set.mem_iInter.mpr (fun j => (live ⟨j.val,j.property⟩).elim)
    have empty' : carrierIntersection (fun i => z '' B i) J=Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      exact Set.mem_iInter.mpr (fun j => (live ⟨j.val,j.property⟩).elim)
    rw [empty B,empty']
    symm
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := (show Function.Surjective z from Quotient.mk_surjective) x
    exact ⟨y,Set.mem_univ _,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ExactOrbitIntersectionsAlong.intersect_with_head
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.exact_orbit_intersections_refine_inside_fixed_carrier
