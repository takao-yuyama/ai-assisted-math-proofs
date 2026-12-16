import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotPeripheralElliptic
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatLabelAction

/-! A labelled red component carries its peripheral stabilizer.
This gives fixed points in the actual cuts when the elevation
is reached in that stage. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) (e : G ≃* loops X o) (P : I → Subgroup G)
variable (p : PeripheralFrame X o Z) [∀ i, Finite (Z i).W]

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev root := AugmentedFoot Z (X := X) (o,0)

def redRoutedSlice (c : Coset P) (u : RedElevation e P Z p c) :
    Slice (peripheralSide Z c.label) (root (o := o) Z) :=
  ⟨u.val,by
    obtain ⟨A,form,_⟩ := u.property
    exact ⟨A,congrArg Subtype.val form⟩⟩

theorem red_elevation_carries_stabilizer
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (c : Coset P) (u : RedElevation e P Z p c) :
    letI := Cube.redLabelAction o e P
    MulAction.stabilizer (Deck (X := X) (o := o)) c ≤
      (basedInclusion (peripheralSide Z c.label) (root (o := o) Z) (redRoutedSlice Z e P p c u)).range.map
        (projectedDeckEquiv Z).toMonoidHom := by
  let _ : MulAction (Deck (X := X) (o := o)) (Coset P) := Cube.redLabelAction o e P
  intro h fix
  let g := (projectedDeckEquiv Z).symm h
  let k := e.symm (Cube.ambientDeckHom o h)
  have tag_fixed : k • c = c := fix
  have reads : inclusion X o e k = Cube.word (projectedDeckEquiv Z g) := by
    rw [show projectedDeckEquiv Z g = h from (projectedDeckEquiv Z).apply_symm_apply h]
    exact congrArg (fun w : loops X o => w.val) (e.apply_symm_apply (Cube.ambientDeckHom o h))
  let w := deck (root (o := o) Z) g u.val
  obtain ⟨A,form,z,corner,pos⟩ := u.property
  obtain ⟨l,rel⟩ := left_translate_peripheral_start X o e p loops_at k c
  have rel' : peripheralStart X o e p c * l.val =
      inclusion X o e k * peripheralStart X o e p c := by
    have read : peripheralStart X o e p (k • c) = peripheralStart X o e p c := congrArg _ tag_fixed
    exact read ▸ rel
  let path := l.property.append (reaches (Z c.label).Y (p c.label) z)
  let new : sites (Z c.label).Y (p c.label) := ⟨_,_,path⟩
  have placed : Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) w) := by
    refine ⟨new,(proj_of_path _ _ path).trans corner,?_⟩
    change peripheralStart X o e p c*(l.val*z.val) =
      siteCoordinate Z (o,0) (deck (root (o := o) Z) g u.val)
    rw [←mul_assoc,rel',mul_assoc,pos,site_coordinate_deck,reads]
  let u' : RedElevation e P Z p c := ⟨w,A,form,placed⟩
  let which := peripheralSide (D := ∅) (t := 0) Z c.label
  let slice := redRoutedSlice Z e P p c
  let start := slice u
  have carries {x y : RedElevation e P Z p c}
      (path : Relation.EqvGen (fun l r : RedElevation e P Z p c => l.val ≤ r.val) x y) :
      Relation.EqvGen (fun l r : Slice which (root (o := o) Z) => l ≤ r) (slice x) (slice y) := by
    induction path with
    | rel _ _ h => exact .rel _ _ h
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  have connected := carries (red_elevation_connected e P Z p sy ir c u u')
  have moved : movePart (root (o := o) Z) which g (inPart which _ start) = inPart which _ start :=
    (Quot.eqvGen_sound connected).symm
  exact ⟨g,(fixes_part which (root (o := o) Z) g start).mp moved,(projectedDeckEquiv Z).apply_symm_apply h⟩

/-- Each peripheral stabilizer of the parity cover has a fixed
vertex in the first actual cut. -/
theorem initial_peripheral_elliptic
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (a : Hyperplane X) (c : Coset P) :
    letI := Cube.redLabelAction o e P
    ∃ v : CutNode (root (o := o) Z) (side Z a 0) (side Z a 1),
      ∀ g : End (root (o := o) Z),
        projectedDeckEquiv Z g ∈ MulAction.stabilizer (Deck (X := X) (o := o)) c →
          move (root (o := o) Z) (side Z a 0) (side Z a 1) g v = v := by
  let _ : MulAction (Deck (X := X) (o := o)) (Coset P) := Cube.redLabelAction o e P
  obtain ⟨x,inside⟩ := peripheral_support_nonempty X o e P Z p c
  obtain ⟨u,tag,_⟩ := peripheral_vertex e P Z p sy ir c x inside
  let w : RedElevation e P Z p c := ⟨u,peripheral_vertex_in_elevation e P Z p tag⟩
  let lift := redRoutedSlice Z e P p c w
  obtain ⟨v,fix⟩ := peripheral_elliptic Z (root (o := o) Z) a c.label lift
  refine ⟨v,fun g h => ?_⟩
  have image := red_elevation_carries_stabilizer Z e P p sy ir loops_at c w h
  obtain ⟨k,hk,read⟩ := image
  exact ((projectedDeckEquiv Z).injective read) ▸ fix k hk

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_elevation_carries_stabilizer
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.initial_peripheral_elliptic
