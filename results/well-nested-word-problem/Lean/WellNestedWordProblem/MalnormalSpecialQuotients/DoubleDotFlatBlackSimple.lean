import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatComponentLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedElevationSimple
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallThickening
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiberOrders

/-! A monochromatic black component of the actual lifted flat
edge is a convex wall component. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
noncomputable section

variable {L V I : Type} [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

private abbrev R (s : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := s.val.face.val.isRight

/-- The colour component fibre and the corresponding wall component
are isomorphic as ordered sets. -/
def flatBlackWallOrderIso (j : BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :
    {s // fiber (classify (R Z)) (.inl j) s} ≃o Cube.WallComponent (blackFlatLabels Z sy ir j) := by
  let proj := blackFlatOrderIso (D := D) (t := t) (a := a) (o := o) Z sy ir
  let label := blackFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir
  have same (s : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
      classOf s.val s.property = j ↔ Cube.edgeLabel o a (proj s) = label j := by
    change classOf s.val s.property = j ↔ label (classOf s.val s.property) = label j
    exact ⟨congrArg label,fun eq => black_flat_labels_injective Z sy ir eq⟩
  exact (blackFiberOrderIso (R (D := D) (t := t) (a := a) (o := o) Z) j).trans
    (restrictOrderIso proj _ _ same)

include sy ir in
theorem flat_black_fiber_simple (j : BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :
    SimplePart (fiber (classify (R Z)) (.inl j)) := by
  intro root
  let label := blackFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir j
  let whole := (flatBlackWallOrderIso Z sy ir j).trans (Cube.wallSupportedOrderIso label sy ir)
  exact simple_of_order_iso whole
    (SupportedCubes.simple_of_convex (Cube.black_coordinates_inside label) sy ir
      (Cube.black_coordinates_convex o a label)) (.mk root)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_black_fiber_simple
