import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedWallEdges

/-! Within the red model the path reading of a face map is the
same as its ambient Artin reading. Red elevation labels therefore
persist along lifted red face paths. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {Q : Peripheral X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedFacePaths : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The product of selected cube directions is read inside the
peripheral complex as a positive path. -/
theorem path_in_cube (R : RedCube Q) (s : Finset (Hyperplane X)) (hs : s ⊆ R.base.axes) :
    Path Q.Y (R.point ∅) (R.base.product s hs) (R.point s) := by
  induction s using Finset.induction_on with
  | empty => exact Path.nil _
  | @insert a s off ih =>
    have sub := Finset.Subset.trans (Finset.subset_insert a s) hs
    have step := R.edges s sub a (hs (Finset.mem_insert_self a s)) off
    have read : R.base.product (insert a s) hs = R.base.product s sub * Cube.axis a :=
      Finset.noncommProd_insert_of_notMem' _ _ _ _ off
    rw [read]
    exact (ih sub).plus _ step

/-- This is the actual red path associated to a red face arrow. -/
theorem path_on_face {A B : RedCube Q} (f : Face A B) :
    Path Q.Y (B.point ∅) (Cube.word (Cube.incidence f.base)) (A.point ∅) := by
  have face := f
  obtain ⟨s,hs,_,_,corner⟩ := face
  have eq : A.corner ∅ = B.corner s := by simpa only [Finset.union_empty] using corner ∅ (Finset.empty_subset _)
  have base : A.base.corner ∅ = B.base.corner s := Prod.ext
    ((A.projects ∅).symm.trans ((congrArg Q.vertex (congrArg Prod.fst eq)).trans (B.projects s)))
    (congrArg (fun t : Q.W × Mask X => t.2) eq)
  have point : A.point ∅ = B.point s := congrArg Prod.fst eq
  simpa only [Cube.word_face,Cube.unique_offset f.base base] using
    (point.symm ▸ path_in_cube B s hs : Path Q.Y (B.point ∅) (B.base.product s hs) (A.point ∅))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

variable {G L V I : Type} [GroupLaw G]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- In the lifted face cover the red label is unchanged along any
red-red arrow. The two initial coordinates differ by the reading
of its base face map. -/
theorem red_origin_of_lifted_face (c : Coset P) {A B : RedCube (Z c.label)} (f : RedCube.Face A B)
    {x y : Artin E} (read : x = y * word (incidence f.base)) :
    AtPeripheralOrigin e P Z p c A x ↔ AtPeripheralOrigin e P Z p c B y := by
  let Q := Z c.label
  let k := word (incidence f.base)
  have h : Path Q.Y (B.point ∅) k (A.point ∅) := RedCube.path_on_face f
  constructor
  · rintro ⟨v,at_,val⟩
    have before := reaches Q.Y (p c.label) v
    rw [at_] at before
    let u : sites Q.Y (p c.label) := ⟨v.val*k⁻¹,B.point ∅,before.append h.reverse⟩
    refine ⟨u,proj_of_path _ _ (before.append h.reverse),?_⟩
    change peripheralStart X o e p c * (v.val*k⁻¹) = y
    rw [←mul_assoc,val,read,mul_inv_cancel_right]
  · rintro ⟨v,at_,val⟩
    have before := reaches Q.Y (p c.label) v
    rw [at_] at before
    let u : sites Q.Y (p c.label) := ⟨v.val*k,A.point ∅,before.append h⟩
    refine ⟨u,proj_of_path _ _ (before.append h),?_⟩
    change peripheralStart X o e p c * (v.val*k) = x
    rw [←mul_assoc,val,read]

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_origin_of_lifted_face
