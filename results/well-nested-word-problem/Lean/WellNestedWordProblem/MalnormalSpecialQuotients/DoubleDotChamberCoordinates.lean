import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFaceDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCutLocal

/-! A face path in the flat part of a double-dot chamber stays in
the developed cut component. Its label is the difference of its
actual Artin coordinates. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotChamberCoordinates : DecidableEq (Hyperplane X) := Classical.decEq _

theorem in_cut_cube (C : Cube X) (D : Finset (Hyperplane X)) (separate : Disjoint C.axes D)
    (s : Finset (Hyperplane X)) (hs : s ⊆ C.axes) :
    Path (CutLocal.cut X (D : Set (Hyperplane X))) (C.point ∅) (C.product s hs) (C.point s) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [product_empty] using
      (Path.nil (X := CutLocal.cut X (D : Set (Hyperplane X))) (C.point ∅))
  | @insert a s off ih =>
    have sub := (Finset.subset_insert a s).trans hs
    have ha := hs (Finset.mem_insert_self a s)
    obtain ⟨e,read⟩ := C.edges s sub a ha off
    have minus : a ∉ D := fun h => Finset.disjoint_left.mp separate ha h
    have advance : (CutLocal.cut X (D : Set (Hyperplane X))).edge
        (color X a) (C.point s) (C.point (insert a s)) := by
      refine ⟨e,?_⟩
      exact fun h => minus (read ▸ h)
    have msg : C.product (insert a s) hs = C.product s sub * axis a :=
      Finset.noncommProd_insert_of_notMem' _ _ _ _ off
    rw [msg]
    exact (ih sub).plus (color X a) advance

theorem cut_path_for_face {A B : Cube X} (f : Face A B)
    (D : Finset (Hyperplane X)) (sep : Disjoint B.axes D) :
    Path (CutLocal.cut X (D : Set (Hyperplane X)))
      (B.corner ∅).1 (word (incidence f)) (A.corner ∅).1 := by
  rw [word_face,corner_offset f]
  exact in_cut_cube B D sep (offset f) (offset_sub f)

/-- Sheet-fixed lifts of the faces of a black chamber. -/
abbrev FlatSite (o : Sheets X) (D : Finset (Hyperplane X)) (t : Mask X) :=
  {u : Site (Foot o) // Disjoint u.face.axes D ∧ ∀ j ∈ D,u.face.sheet j = t j}

variable [Finite L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable {o : Sheets X} {D : Finset (Hyperplane X)} {t : Mask X}

include sy ir in
/-- A face step gives a path in the correct cut model with label
obtained from the end-to-end developed coordinate. -/
theorem cut_path_of_flat_step {u v : FlatSite o D t} (h : u ≤ v) :
    Path (CutLocal.cut X (D : Set (Hyperplane X))) (u.val.face.corner ∅).1
      ((coordinate u.val)⁻¹ * coordinate v.val) (v.val.face.corner ∅).1 := by
  obtain ⟨f,value⟩ := (le_iff_coordinates sy ir u.val v.val).mp h
  rw [value,inv_mul_cancel_left]
  exact (cut_path_for_face f D v.property.1).reverse

include sy ir in
/-- Connected lifted black chambers project into a single actual
geodesically convex component of the cut development. -/
theorem cut_path_of_flat_component {u v : FlatSite o D t}
    (h : Relation.EqvGen (fun a b : FlatSite o D t => a ≤ b) u v) :
    Path (CutLocal.cut X (D : Set (Hyperplane X))) (u.val.face.corner ∅).1
      ((coordinate u.val)⁻¹ * coordinate v.val) (v.val.face.corner ∅).1 := by
  induction h with
  | rel _ _ e => exact cut_path_of_flat_step sy ir e
  | refl u => rw [inv_mul_cancel]; exact .nil _
  | symm u v _ path =>
    simpa only [mul_inv_rev,inv_inv] using path.reverse
  | trans u v w _ _ first last =>
    have whole := first.append last
    rwa [mul_assoc,mul_inv_cancel_left] at whole

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.cut_path_of_flat_component
