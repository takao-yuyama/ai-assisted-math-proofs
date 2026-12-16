import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotBlackFlatCoordinates
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedElevationConnectivity
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedElevationLabels

/-! The red components of the actual lifted flat slice are
exactly the developed peripheral elevations. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

abbrev RedFlatLift :=
  {s : FlatLift (D := D) (t := t) (a := a) (o := o) Z // s.val.face.val.isRight}

/-- Red cells in one developed elevation are actual red cells of
the flat lifted common slice, irrespective of the old cuts. -/
def redFlatOfElevation (c : Coset P) (u : RedElevation e P Z p c) :
    RedFlatLift (D := D) (t := t) (a := a) (o := o) Z := by
  refine ⟨⟨u.val,?_⟩,?_⟩
  · obtain ⟨R,shape,_⟩ := u.property
    rw [shape]
    exact ⟨⟨⟨⟨.inr ⟨c.label,R⟩,trivial⟩,trivial⟩,trivial⟩,rfl⟩
  · obtain ⟨R,shape,_⟩ := u.property
    rw [shape]
    rfl

omit [Fintype L] [Finite V] [∀ i,Finite (Z i).W] in
private theorem red_shape (u : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    ∃ i : I, ∃ R : RedCube (Z i), u.val.val.face = originalRed Z i R := by
  rcases state : u.val.val.face.val with black | ⟨i,R⟩
  · have h : (Sum.inl black : Cell Z).isRight := state ▸ u.property
    exact False.elim (Bool.false_ne_true h)
  · exact ⟨i,R,Subtype.ext state⟩

variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

omit [Fintype L] [Finite V] in
include loops_at reach in
/-- Each red lift lies in a unique elevation of the red cover. -/
theorem red_flat_covered (u : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    ∃! c : Coset P, ∃ R : RedCube (Z c.label),
      u.val.val.face = originalRed Z c.label R ∧
        Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) u.val.val) := by
  obtain ⟨i,R,shape⟩ := red_shape Z u
  exact red_elevation_unique e P Z p loops_at i R u.val.val shape (reach i _)

private theorem red_flat_related_of_elevation (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (u v : RedElevation e P Z p c) :
    Relation.EqvGen (fun x y : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y)
      (redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c u)
      (redFlatOfElevation e P Z p c v) := by
  have join := red_elevation_connected e P Z p sy ir c u v
  induction join with
  | rel x y h => exact .rel _ _ h
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih jh => exact .trans _ _ _ ih jh

/-- Comparable red cells remain in the same peripheral elevation. -/
theorem red_flat_elevation_monotone (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {u v : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z} (h : u ≤ v) {c : Coset P}
    (entry : ∃ A : RedCube (Z c.label), u.val.val.face = originalRed Z c.label A ∧
      Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) u.val.val)) :
    ∃ B : RedCube (Z c.label), v.val.val.face = originalRed Z c.label B ∧
      Cube.AtPeripheralOrigin e P Z p c B (siteCoordinate Z (o,0) v.val.val) := by
  obtain ⟨A,shape_u,tag⟩ := entry
  obtain ⟨i,B,shape_v⟩ := red_shape Z v
  have raw : Cell.Face Z (.inr ⟨c.label,A⟩) (.inr ⟨i,B⟩) := by
    have face := (show u.val.val ≤ v.val.val from h).choose
    rw [shape_u,shape_v] at face
    exact face
  have eq : c.label = i := EndCells.same_red_index Z raw
  subst i
  exact ⟨B,shape_v,(red_elevation_of_le e P Z p sy ir c u.val.val v.val.val shape_u shape_v h).mp tag⟩

/-- The red lifts of a fixed elevation give a connected fiber. -/
theorem red_flat_related (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (u v : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z)
    (entry_u : ∃ A : RedCube (Z c.label), u.val.val.face = originalRed Z c.label A ∧
      Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) u.val.val))
    (entry_v : ∃ A : RedCube (Z c.label), v.val.val.face = originalRed Z c.label A ∧
      Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) v.val.val)) :
    Relation.EqvGen (fun x y : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y) u v := by
  let x : RedElevation e P Z p c := ⟨u.val.val,entry_u⟩
  let y : RedElevation e P Z p c := ⟨v.val.val,entry_v⟩
  have same_u : redFlatOfElevation e P Z p c x = u := Subtype.ext (Subtype.ext rfl)
  have same_v : redFlatOfElevation e P Z p c y = v := Subtype.ext (Subtype.ext rfl)
  have path := red_flat_related_of_elevation (D := D) (t := t) (a := a) e P Z p sy ir c x y
  rwa [same_u,same_v] at path

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_flat_covered
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_flat_related
