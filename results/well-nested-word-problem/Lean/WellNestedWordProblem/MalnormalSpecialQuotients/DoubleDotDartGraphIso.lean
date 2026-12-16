import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatDartGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.DartComponents

/-! The graph of actual monochromatic components and darts is
precisely the geometric graph of transverse carrier contacts. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X) (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev R (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Prop := u.val.face.val.isRight
private abbrev BL := blackFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir
private abbrev RL := redFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir e P p loops_at reach

omit [∀ i,Finite (Z i).W] in
theorem black_flat_labels_surjective :
    Function.Surjective (BL (D := D) (t := t) (a := a) (o := o) Z sy ir) := by
  rintro ⟨_,⟨u,rfl⟩⟩
  let F := blackFlatOrderIso (D := D) (t := t) (a := a) (o := o) Z sy ir
  let v := F.symm u
  refine ⟨classOf v.val v.property,?_⟩
  change Cube.edgeLabel o a (F v) = Cube.edgeLabel o a u
  rw [F.apply_symm_apply]

theorem red_flat_labels_surjective :
    Function.Surjective (RL (D := D) (t := t) (a := a) (o := o) Z e P p sy ir loops_at reach) := by
  intro c
  obtain ⟨x,inside⟩ := peripheral_support_nonempty X o e P Z p c
  obtain ⟨v,region,_⟩ := peripheral_vertex e P Z p sy ir c x inside
  let s : RedElevation e P Z p c := ⟨v,peripheral_vertex_in_elevation e P Z p region⟩
  let u := redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c s
  refine ⟨classOf u.val u.property,?_⟩
  exact ((red_flat_covered e P Z p loops_at reach u).choose_spec.2 c s.property).symm

include sy ir in
theorem transverse_has_mixed (b : Cube.EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (h : Cube.transverseContact o a e P Z p b c) :
    Nonempty (MixedWallIncidence e P Z p b c) := by
  obtain ⟨x,hx,A,y,edge,face,axis,entry⟩ := Cube.red_cube_from_transverse_contact o a e P Z p b c h
  obtain ⟨u,label,shape,read⟩ := Cube.wall_site_for_edge b hx edge axis
  obtain ⟨v,w,v_face,w_face,v_proj,w_proj,attach⟩ :=
    mixed_incidence_at Z (o,0) sy ir u.val.val c.label A (shape.trans face.symm)
  have inside : Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) w) := by
    change Cube.AtPeripheralOrigin e P Z p c A (Cube.coordinate (blackProjection Z (o,0) w))
    rwa [w_proj,read]
  exact ⟨⟨u,A,v,w,v_face,w_face,v_proj,label,inside,attach⟩⟩

theorem dart_iff_transverse
    (b : BlackFlatComponents (D := D) (t := t) (a := a) (o := o) Z)
    (c : RedFlatComponents (D := D) (t := t) (a := a) (o := o) Z) :
    Nonempty (Dart (classify (R Z)) b c) ↔
      Cube.transverseContact o a e P Z p (BL Z sy ir b) (RL Z e P p sy ir loops_at reach c) := by
  constructor
  · rintro ⟨d⟩
    let f := mixedOfDart Z e P p sy ir loops_at reach d
    obtain ⟨⟨x,hx,read⟩,⟨u,hu,eq⟩,⟨y,hy,inside⟩⟩ := f.origin_in_contact sy ir
    have same : u = x := Subtype.ext (eq.trans read.symm)
    exact ⟨x,hx,y,inside.trans (congrArg (· * gen E (color X a)) read.symm),same ▸ hu,hy⟩
  · intro h
    obtain ⟨f⟩ := transverse_has_mixed Z e P p sy ir _ _ h
    exact ⟨dartOfMixed Z e P p sy ir loops_at reach f⟩

/-- The actual dart graph has the physical black labels and the
peripheral cosets as its vertices, with transverse contacts as edges. -/
def actualDartGraphIso :
    graph (classify (R (D := D) (t := t) (a := a) (o := o) Z)) ≃g
      Cube.transverseGraph (D := D) (t := t) o a e P Z p where
  toEquiv := Equiv.sumCongr
    (Equiv.ofBijective (BL Z sy ir) ⟨black_flat_labels_injective Z sy ir,black_flat_labels_surjective Z sy ir⟩)
    (Equiv.ofBijective (RL Z e P p sy ir loops_at reach)
      ⟨red_flat_labels_injective Z sy ir e P p loops_at reach,
        red_flat_labels_surjective Z e P p sy ir loops_at reach⟩)
  map_rel_iff' := by
    rintro (b|c) (b'|c')
    · exact Iff.rfl
    · exact (dart_iff_transverse Z e P p sy ir loops_at reach b c').symm
    · exact (dart_iff_transverse Z e P p sy ir loops_at reach b' c).symm
    · exact Iff.rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actualDartGraphIso
