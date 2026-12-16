import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatComponentLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedElevationSimple
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiberOrders

/-! A monochromatic red component of the flat lifted edge is an
actual red elevation and has trivial based groups. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev R (s : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := s.val.face.val.isRight
private abbrev Labels := redFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir e P p loops_at reach

/-- The colour component fibre and the corresponding red elevation
are isomorphic as ordered sets. -/
def flatRedElevationOrderIso (j : RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :
    {s // fiber (classify (R Z)) (.inr j) s} ≃o RedElevation e P Z p (Labels e P Z p sy ir loops_at reach j) := by
  let label := Labels (D := D) (t := t) (a := a) e P Z p sy ir loops_at reach
  let c := label j
  let redIso := redFiberOrderIso (R (D := D) (t := t) (a := a) (o := o) Z) j
  let piece := {s : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z // classOf s.val s.property = j}
  let toElevation (s : piece) : RedElevation e P Z p c := by
    refine ⟨s.val.val.val,?_⟩
    let belongs (d : Coset P) : Prop := ∃ R : RedCube (Z d.label),
      s.val.val.val.face = originalRed Z d.label R ∧
        Cube.AtPeripheralOrigin e P Z p d R (siteCoordinate Z (o,0) s.val.val.val)
    have tag : flatPeripheralLabel Z e P p loops_at reach s.val = c := congrArg label s.property
    exact Eq.mp (congrArg belongs tag) (flat_peripheral_label_spec Z e P p loops_at reach s.val)
  let fromElevation (v : RedElevation e P Z p c) : piece := by
    let s := redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c v
    have tag : c = flatPeripheralLabel Z e P p loops_at reach s :=
      (red_flat_covered e P Z p loops_at reach s).choose_spec.2 c v.property
    refine ⟨s,red_flat_labels_injective Z sy ir e P p loops_at reach ?_⟩
    exact tag.symm
  let iso : piece ≃o RedElevation e P Z p c := {
    toFun := toElevation
    invFun := fromElevation
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  exact redIso.trans iso

include e P p sy ir loops_at reach in
theorem flat_red_fiber_simple (j : RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :
    SimplePart (fiber (classify (R Z)) (.inr j)) := by
  intro root
  exact simple_of_order_iso (flatRedElevationOrderIso e P Z p sy ir loops_at reach j)
    (red_elevation_simple e P Z p sy ir _) (.mk root)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_red_fiber_simple
