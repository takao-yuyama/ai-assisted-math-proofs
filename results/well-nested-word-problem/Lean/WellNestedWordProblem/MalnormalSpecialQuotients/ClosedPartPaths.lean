import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceRestriction

/-! A part closed under passage along a face incidence also
contains every groupoid path that starts in it. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {C : Type} [Preorder C]
variable (P : C → Prop) (closed : ∀ ⦃x y : C⦄, x ≤ y → (P x ↔ P y))

include closed in
theorem path_stays_in_closed_part {x y : FreeGroupoid C} (f : x ⟶ y) :
    P x.as.as ↔ P y.as.as := by
  induction f using FreeGroupoid.hom_rec with
  | @homMk x y f => exact closed (leOfHom f)
  | comp _ _ hf hg => exact hf.trans hg
  | inv _ h => exact h.symm

include closed in
theorem closed_part_lift {x y : FreeGroupoid C} (f : x ⟶ y) :
    ∀ (hx : P x.as.as) (hy : P y.as.as),
      ∃ q : FreeGroupoid.mk (⟨x.as.as,hx⟩ : Subtype P) ⟶ FreeGroupoid.mk (⟨y.as.as,hy⟩ : Subtype P),
        (fromPart P).map q = f := by
  induction f using FreeGroupoid.hom_rec with
  | @homMk x y f =>
    intro hx hy
    let q : (⟨x,hx⟩ : Subtype P) ⟶ (⟨y,hy⟩ : Subtype P) := homOfLE (leOfHom f)
    exact ⟨FreeGroupoid.homMk q,(FreeGroupoid.map_map_homMk _ q).trans (congrArg FreeGroupoid.homMk (Subsingleton.elim ..))⟩
  | @comp x y z f g ih jh =>
    intro hx hz
    have hy := (path_stays_in_closed_part P closed f).mp hx
    obtain ⟨p,hp⟩ := ih hx hy
    obtain ⟨q,hq⟩ := jh hy hz
    exact ⟨p ≫ q,((fromPart P).map_comp p q).trans (congrArg₂ (· ≫ ·) hp hq)⟩
  | @inv x y f ih =>
    intro hy hx
    obtain ⟨p,hp⟩ := ih hx hy
    exact ⟨CategoryTheory.inv p,((fromPart P).map_inv p).trans
      (congrArg (fun z : x ⟶ y => CategoryTheory.inv z) hp)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover.closed_part_lift
