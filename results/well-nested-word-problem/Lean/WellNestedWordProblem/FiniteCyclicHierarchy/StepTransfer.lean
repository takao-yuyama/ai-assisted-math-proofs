import WellNestedWordProblem.FiniteCyclicHierarchy.InducedComplex
import WellNestedWordProblem.FiniteCyclicHierarchy.MappedLive

/-! At equal face-orbit counts, a geometric face transfer identifies
the induced face sets. A local statement about finite families in one
copy therefore yields the global advancement statement. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

open WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {G H : Type} [Group G] [Group H] {K : Subgroup H}
variable {P : ActionComplex H} {Q : ActionComplex K}

local instance instMulActionFace_wNCyclicHierarchyStepTransfer : MulAction H P.Face := P.faceAction
local instance instMulActionSubtypeMemSubgroupFace_wNCyclicHierarchyStepTransfer : MulAction K Q.Face := Q.faceAction

variable (F : FaceTransfer H K P.Face Q.Face)
variable (card : Nat.card Q.Orbits = Nat.card P.Orbits)

include card in
theorem covers_orbits (t : P.Face) : ∃ g : H, g • t ∈ F.eligible := by
  let _ : Finite (Parent (G := H) (X := P.Face)) := P.finiteFaces
  obtain ⟨q, hit⟩ := (F.bijective_maps_of_card_eq card).1.surjective
    (⟦t⟧ : Parent (G := H) (X := P.Face))
  let _ := F.domainAction
  induction q using Quotient.inductionOn with
  | _ f =>
    change (⟦f.val⟧ : Parent (G := H) (X := P.Face)) = ⟦t⟧ at hit
    obtain ⟨g, move⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hit))
    exact ⟨g, move.symm ▸ f.property⟩

include card in
theorem image_bijective : Function.Bijective F.image := by
  let _ : Finite (Parent (G := H) (X := P.Face)) := P.finiteFaces
  exact F.image_bijective_of_card_eq card Q.face_free

variable (j : H →* G)

noncomputable def inducedEquiv : Q.IndFace (j.comp K.subtype) ≃ P.IndFace j :=
  Equiv.ofBijective (F.inducedEmbedding j (F.image_bijective card))
    ⟨F.inducedEmbedding_injective j _, F.inducedEmbedding_surjective j _ (F.covers_orbits card)⟩

theorem inducedEquiv_on_image (a : G) (t : F.eligible) :
    F.inducedEquiv card j (Induced.mk (j.comp K.subtype) a (F.image t)) = Induced.mk j a t.val :=
  F.inducedEmbedding_mk j _ a t

theorem inducedEquiv_smul (g : G) (t : Q.IndFace (j.comp K.subtype)) :
    F.inducedEquiv card j (g • t) = g • F.inducedEquiv card j t :=
  F.inducedEmbedding_smul j _ _ _

theorem inducedEquiv_in_copy (a : G) (t : Q.Face) :
    ∃ p : F.eligible,
      F.inducedEquiv card j (Induced.mk (j.comp K.subtype) a t) = Induced.mk j a p.val := by
  obtain ⟨p, rfl⟩ := F.onto t
  exact ⟨p, F.inducedEquiv_on_image card j a p⟩

def followsAfter (g : H) (p q : P.Face) : Prop :=
  ∃ (hp : g • p ∈ F.eligible) (hq : g • q ∈ F.eligible),
    Q.complex.FollowsFace (F.image ⟨g • p, hp⟩) (F.image ⟨g • q, hq⟩)

/-- The finite family survives after moving the surviving faces into
the chosen child. If all faces survive, its old arrows persist. -/
def AdvancesInCopy : Prop :=
  ∀ W, MinimalLive P.complex.FollowsFace W →
    ∃ U, U ⊆ W ∧ ∃ g : H, Live (F.followsAfter g) U ∧
      (U = W → ∀ x ∈ W, ∀ y ∈ W, P.complex.FollowsFace x y → F.followsAfter g x y)

theorem followsAfter_induced (inj : Function.Injective j) {g : H} {x y : P.Face}
    (step : F.followsAfter g x y) (a : G) :
    Q.followsInd (j.comp K.subtype)
      ((F.inducedEquiv card j).symm (Induced.mk j a x))
      ((F.inducedEquiv card j).symm (Induced.mk j a y)) := by
  obtain ⟨hx, hy, next⟩ := step
  have eq (p : P.Face) (inside : g • p ∈ F.eligible) :
      (F.inducedEquiv card j).symm (Induced.mk j a p) =
        Induced.mk (j.comp K.subtype) (a * (j g)⁻¹) (F.image ⟨g • p, inside⟩) := by
    apply (F.inducedEquiv card j).injective
    rw [Equiv.apply_symm_apply, F.inducedEquiv_on_image]
    change Induced.mk j a p = Induced.mk j (a * (j g)⁻¹) (g • p)
    exact ((Induced.shift j (a * (j g)⁻¹) g p).trans (by rw [inv_mul_cancel_right])).symm
  rw [eq x hx, eq y hy]
  exact (ActionComplex.followsInd_mk (j := j.comp K.subtype) (inj.comp K.subtype_injective) _ _ _).mpr next

theorem advances_induced (inj : Function.Injective j) (advance : F.AdvancesInCopy) :
    Advances (P.followsInd j)
      (fun x y => Q.followsInd (j.comp K.subtype)
        ((F.inducedEquiv card j).symm x) ((F.inducedEquiv card j).symm y)) := by
  classical
  intro T minimal
  obtain ⟨a, inside⟩ := ActionComplex.minimal_in_copy minimal
  let copy : P.Face ↪ P.IndFace j := ⟨Induced.mk j a, fun _ _ => Induced.fixedCopy_inj j inj a⟩
  obtain ⟨W, hW⟩ := exists_preimage_finset copy T inside
  have minimalW : MinimalLive P.complex.FollowsFace W :=
    (minimalLive_map_iff copy (fun x _ y _ => ActionComplex.followsInd_mk inj a x y)).mp
      (hW.symm ▸ minimal)
  obtain ⟨U, sub, g, good, keep⟩ := advance W minimalW
  refine ⟨U.map copy, hW ▸ Finset.map_subset_map.mpr sub, ?_, ?_⟩
  · refine ⟨good.1.map, fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q, hq, step⟩ := good.2 p hp
    exact ⟨copy q, Finset.mem_map_of_mem _ hq, F.followsAfter_induced card j inj step a⟩
  · intro same x hx y hy next
    have Ueq : U = W := Finset.map_injective copy (same.trans hW.symm)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp (hW.symm ▸ hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (hW.symm ▸ hy)
    exact F.followsAfter_induced card j inj (keep Ueq p hp q hq
      ((ActionComplex.followsInd_mk inj a p q).mp next)) a

end WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer.advances_induced
