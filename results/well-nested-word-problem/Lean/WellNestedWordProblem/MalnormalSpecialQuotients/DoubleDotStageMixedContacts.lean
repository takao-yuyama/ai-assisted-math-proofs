import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageColorLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiberOrders

/-! The mixed incidences in a whole flat stage are exactly the
intersections of its black cut blocks and peripheral elevations. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev Live := CutLocal.live X o (D : Set (Hyperplane X)) t
private abbrev block (b : Live (D := D) (t := t) (X := X) (o := o)) :=
  CutLocal.block X o (D : Set (Hyperplane X)) b.val

include sy ir loops_at reach in
theorem mixed_stage_origin_in_peripheral
    (u : BlackStageLift (D := D) (t := t) (o := o) Z)
    (v : RedStageLift (D := D) (t := t) (o := o) Z) (inc : u.val ≤ v.val) :
    Cube.physicalSite o (toFlatStageBlack Z u) ∈ peripheralSupport X o e P Z p
      (stageRedLabel Z e P p loops_at reach v) := by
  let c := stageRedLabel Z e P p loops_at reach v
  obtain ⟨R,shape,tag⟩ := stage_red_label_spec Z e P p loops_at reach v
  have right : (blackProjection Z (o,0) v.val.val).face = R.base := congrArg (project Z) shape
  obtain ⟨f,read⟩ := (Cube.le_iff_coordinates sy ir _ _).mp (projection_monotone Z (o,0) inc)
  let s := Cube.offset f
  let sub := (Cube.offset_sub f).trans_eq (congrArg Cube.axes right)
  have word : Cube.word (Cube.incidence f) = R.base.product s sub := Cube.word_face f
  let x := Cube.physicalSite o (toFlatStageBlack Z u)
  apply red_corner_in_support e P Z p c R tag s sub x
  change Cube.coordinate (blackProjection Z (o,0) u.val.val) =
    Cube.coordinate (blackProjection Z (o,0) v.val.val) * R.base.product s sub
  rw [read,←word,inv_mul_cancel_right]

include sy ir loops_at reach in
/-- A physical common point gives an actual black and red
vertex incidence, with both component labels prescribed. -/
theorem stage_mixed_of_intersection (b : Live (D := D) (t := t) (X := X) (o := o)) (c : Coset P)
    (x : sites X o) (hx : x ∈ block b) (red : x ∈ peripheralSupport X o e P Z p c) :
    ∃ (u : BlackStageLift (D := D) (t := t) (o := o) Z) (v : RedStageLift (D := D) (t := t) (o := o) Z),
      stageBlackLabel Z u = b ∧ stageRedLabel Z e P p loops_at reach v = c ∧ u.val ≤ v.val := by
  let phase := fun j hj => CutLocal.in_phase X o (D : Set (Hyperplane X)) t b hx j hj
  let k := Cube.vertexLift (CutLocal.lifted X o x) phase
  let u := fromFlatStageBlack Z k
  have first : toFlatStageBlack Z u = k := flat_stage_black_projection_roundtrip Z k
  have read : Cube.coordinate k.val = x.val := Cube.coordinate_vertexLift _ _
  have point : Cube.physicalSite o k = x := Subtype.ext read
  have label_u : stageBlackLabel Z u = b := by
    apply Subtype.ext
    change CutLocal.label X o (D : Set (Hyperplane X)) (Cube.physicalSite o (toFlatStageBlack Z u)) = b.val
    rwa [first,point]
  obtain ⟨w,inside,_⟩ := peripheral_vertex e P Z p sy ir c x red
  let y : RedElevation e P Z p c := ⟨w,peripheral_vertex_in_elevation e P Z p inside⟩
  let v := fromFlatStageElevation (D := D) (t := t) Z e P p c y
  refine ⟨u,v,label_u,stage_red_label_of_elevation Z e P p loops_at reach c y,?_⟩
  obtain ⟨q,shape,coord,tag⟩ := inside
  let R := RedCube.vertex (q,CutLocal.sheet X o x)
  obtain ⟨z,point_z,z_read⟩ := tag
  have endpoint : proj (Z c.label).Y (p c.label) z = q := point_z
  have base_q : (Z c.label).vertex q = proj X o x :=
    (congrArg (Z c.label).vertex endpoint).symm.trans
      (Cube.peripheral_support_project e P Z p c x z z_read)
  have base_shape : R.base = k.val.face := congrArg Cube.vertex (Prod.ext base_q rfl)
  have projection : blackProjection Z (o,0) w = k.val :=
    Cube.lift_eq_of_face_coordinate sy ir ((congrArg (project Z) shape).trans base_shape) (coord.trans read.symm)
  have shape_u : u.val.val.face = original (t := 0) Z k.val.face :=
    (flat_stage_black_shape Z u).trans (congrArg (fun k : Cube.FlatSite (X := X) (o,0) D t =>
      original (t := 0) Z k.val.face) first)
  apply augmented_le_of_projected_le Z (o,0) sy ir
  · change u.val.val.face ≤ w.face
    rw [shape_u,shape]
    exact Cell.Face.attach c.label (base_shape ▸ Cube.Face.refl R.base)
  · change (toFlatStageBlack Z u).val ≤ blackProjection Z (o,0) w
    rw [first,projection]

theorem stage_dart_iff_intersection
    (b : BlackStageComponents (D := D) (t := t) (o := o) Z)
    (c : RedStageComponents (D := D) (t := t) (o := o) Z) :
    Nonempty (Dart (classify (flatStageRed Z)) b c) ↔
      meet (block (stageBlackLabels Z sy ir b))
        (peripheralSupport X o e P Z p (stageRedLabels Z sy ir e P p loops_at reach c)) := by
  let bc := blackFiberOrderIso (flatStageRed (D := D) (t := t) (o := o) Z) b
  let rc := redFiberOrderIso (flatStageRed (D := D) (t := t) (o := o) Z) c
  constructor
  · rintro ⟨f⟩
    let u := bc f.val.1
    let v := rc f.val.2
    have label_u : stageBlackLabel Z u.val = stageBlackLabels Z sy ir b :=
      congrArg (stageBlackLabels Z sy ir) u.property
    have label_v : stageRedLabel Z e P p loops_at reach v.val = stageRedLabels Z sy ir e P p loops_at reach c :=
      congrArg (stageRedLabels Z sy ir e P p loops_at reach) v.property
    let x := Cube.physicalSite o (toFlatStageBlack Z u.val)
    have here : x ∈ block (stageBlackLabel Z u.val) := rfl
    have red := mixed_stage_origin_in_peripheral Z sy ir e P p loops_at reach u.val v.val f.property
    exact ⟨x,label_u ▸ here,label_v ▸ red⟩
  · rintro ⟨x,black,red⟩
    obtain ⟨u,v,label_u,label_v,inc⟩ := stage_mixed_of_intersection Z sy ir e P p loops_at reach _ _ x black red
    have first : classOf u.val u.property = b := (stage_black_labels_bijective Z sy ir).1 label_u
    have last : classOf v.val v.property = c := (stage_red_labels_bijective Z sy ir e P p loops_at reach).1 label_v
    exact ⟨⟨(bc.symm ⟨u,first⟩,rc.symm ⟨v,last⟩),inc⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.stage_dart_iff_intersection
