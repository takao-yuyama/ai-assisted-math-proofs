import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatStabilizer

/-! The geometric carrier union of an actual flat component is
exactly the set of coordinates of its lifted faces. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev Color := Cube.EdgeCarrierLabel (D := D) (t := t) o a ⊕ Coset P
private abbrev red (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := u.val.face.val.isRight
private abbrev label := actualFlatLabel (D := D) (t := t) (a := a) Z sy ir e P p loops_at reach

def flatLabelCarrier : Color (P := P) (D := D) (t := t) (o := o) (a := a) → Set (sites X o)
  | .inl b => Cube.edgeCarrier o a b
  | .inr c => peripheralSupport X o e P Z p c

theorem label_of_black_lift (u : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    label Z sy ir e P p loops_at reach u.val = .inl (Cube.edgeLabel o a (toWall Z u)) := by
  unfold label actualFlatLabel
  rw [black_kind (red Z) u.property]
  rfl

theorem label_of_red_lift (u : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    label Z sy ir e P p loops_at reach u.val =
      .inr (flatPeripheralLabel Z e P p loops_at reach u) := by
  unfold label actualFlatLabel
  rw [red_kind (red Z) u.property]
  rfl

theorem flat_origin_in_carrier (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    augmentedOrigin Z u.val ∈ flatLabelCarrier Z e P p (label Z sy ir e P p loops_at reach u) := by
  by_cases bit : red Z u
  · let v : RedFlatLift (D := D) (t := t) (a := a) (o := o) Z := ⟨u,bit⟩
    rw [label_of_red_lift Z sy ir e P p loops_at reach v]
    obtain ⟨A,shape,v,corner,coord⟩ := flat_peripheral_label_spec Z e P p loops_at reach v
    exact ⟨v,coord⟩
  · let v : BlackFlatLift (D := D) (t := t) (a := a) (o := o) Z := ⟨u,bit⟩
    rw [label_of_black_lift Z sy ir e P p loops_at reach v]
    have coord : augmentedOrigin Z u.val = Cube.physicalSite o (toWall Z v).val :=
      Subtype.ext (congrArg Cube.coordinate (to_wall_projection Z v))
    exact coord.symm ▸ Cube.wall_carrier_contains_origin o (toWall Z v)

theorem site_of_flat_label (b : Color (P := P) (D := D) (t := t) (o := o) (a := a))
    (x : sites X o) (hx : x ∈ flatLabelCarrier Z e P p b) :
    ∃ u : FlatLift (D := D) (t := t) (a := a) (o := o) Z,
      label Z sy ir e P p loops_at reach u = b ∧ augmentedOrigin Z u.val = x := by
  cases b with
  | inl b =>
    obtain ⟨w,⟨_,where_,coord⟩,_⟩ := Cube.wall_vertex_over_origin sy ir b x hx
    let u := fromWall Z w
    let iso := blackFlatOrderIso (D := D) (t := t) (a := a) (o := o) Z sy ir
    refine ⟨u.val,(label_of_black_lift Z sy ir e P p loops_at reach u).trans ?_,?_⟩
    · exact congrArg Sum.inl ((congrArg (Cube.edgeLabel o a) (iso.apply_symm_apply w)).trans where_)
    · exact Subtype.ext ((congrArg Cube.coordinate (from_wall_projection Z w)).trans (congrArg Subtype.val coord))
  | inr c =>
    obtain ⟨w,here,_⟩ := peripheral_vertex e P Z p sy ir c x hx
    let v : RedElevation e P Z p c := ⟨w,peripheral_vertex_in_elevation e P Z p here⟩
    let u := redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c v
    have same := ((red_flat_covered e P Z p loops_at reach u).choose_spec.2 c v.property).symm
    refine ⟨u.val,(label_of_red_lift Z sy ir e P p loops_at reach u).trans (congrArg Sum.inr same),?_⟩
    obtain ⟨q,face,coord,tag⟩ := here
    exact Subtype.ext coord

/-- The support of a flat component is the union of the carriers
in the corresponding geometric graph component. -/
theorem flat_component_coordinates (root : FlatLift (D := D) (t := t) (a := a) (o := o) Z) (x : sites X o) :
    (∃ u : FlatLift (D := D) (t := t) (a := a) (o := o) Z,
      Relation.EqvGen (fun u v : FlatLift (D := D) (t := t) (a := a) (o := o) Z => u ≤ v) root u ∧
        augmentedOrigin Z u.val = x) ↔
    ∃ b, (Cube.transverseGraph (D := D) (t := t) o a e P Z p).Reachable
      (label Z sy ir e P p loops_at reach root) b ∧ x ∈ flatLabelCarrier Z e P p b := by
  constructor
  · rintro ⟨u,path,rfl⟩
    exact ⟨_,(actual_flat_reachable_iff Z sy ir e P p loops_at reach root u).mpr path,
      flat_origin_in_carrier Z sy ir e P p loops_at reach u⟩
  · rintro ⟨b,path,inside⟩
    obtain ⟨u,same,coord⟩ := site_of_flat_label Z sy ir e P p loops_at reach b x inside
    have moved : (Cube.transverseGraph (D := D) (t := t) o a e P Z p).Reachable
        (label Z sy ir e P p loops_at reach root) (label Z sy ir e P p loops_at reach u) :=
      (congrArg (fun k => (Cube.transverseGraph (D := D) (t := t) o a e P Z p).Reachable
        (label Z sy ir e P p loops_at reach root) k) same).mpr path
    exact ⟨u,(actual_flat_reachable_iff Z sy ir e P p loops_at reach root u).mp moved,coord⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_component_coordinates
