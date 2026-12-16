import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotParallelWallPaths

/-! A signed cut edge with a link label lifts to motion inside one
black wall component. The new origin has the expected Artin
coordinate, and the next cut direction stays present. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallSteps : DecidableEq (Hyperplane X) := Classical.decEq _
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X}

abbrev WallConnected {a : Hyperplane X} (u v : WallSite (D := D) (t := t) o a) :=
  Relation.EqvGen (fun x y : WallSite (D := D) (t := t) o a => x ≤ y) u v

def wallOrigin {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a) : Sheets X :=
  u.val.val.face.corner ∅

theorem wallOrigin_phase {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a) (j : Hyperplane X) (hj : j ∈ D) :
    (wallOrigin u).2 j = t j := by
  change (u.val.val.face.sheet + bits X ∅) j = t j
  rw [bits_empty,add_zero]
  exact u.val.property.2 j hj

private abbrev resetAxis {a b : Hyperplane X} (eq : a = b) (u : WallSite (D := D) (t := t) o a) :
    WallSite (D := D) (t := t) o b := ⟨u.val,eq ▸ u.property⟩

private theorem recompute_connection {a b : Hyperplane X} (eq : a = b)
    {u v : WallSite (D := D) (t := t) o a} (h : WallConnected u v) :
    WallConnected (resetAxis eq u) (resetAxis eq v) := by
  induction h with
  | rel _ _ edge => exact .rel _ _ edge
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

variable [Finite L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
private theorem same_wall_site {a : Hyperplane X} {u v : WallSite (D := D) (t := t) o a}
    (face : u.val.val.face = v.val.val.face) (coord : coordinate u.val.val = coordinate v.val.val) :
    u = v :=
  Subtype.ext (Subtype.ext (lift_eq_of_face_coordinate sy ir face coord))

include sy ir in
/-- A positive link generator moves the origin by its generator. -/
theorem wall_positive_step {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a)
    {b : L} {z : Sheets X} (step : (cover X).edge b (wallOrigin u) z)
    (off : axisOf step ∉ D) (comm : E (color X a) b) :
    ∃ v : WallSite (D := D) (t := t) o a,
      wallOrigin v = z ∧ coordinate v.val.val = coordinate u.val.val*gen E b ∧ WallConnected u v := by
  obtain ⟨q,edge,axis_eq,low,low_face,low_coord,low_le⟩ := lower_wall_line sy ir u
  have off_a : axisOf edge ∉ D := fun h =>
    Finset.disjoint_left.mp u.val.property.1 u.property (axis_eq ▸ h)
  obtain ⟨w,qw,zw⟩ := ((cover X).corners (color X a) b comm).pp edge step
  obtain ⟨left,right,face_l,face_r,coord_l,coord_r,path⟩ :=
    parallel_wall_lifts sy ir comm edge step qw zw off_a off
      (coordinate_path u.val.val) (wallOrigin_phase u)
  let v := resetAxis axis_eq right
  have start : resetAxis axis_eq left = low :=
    same_wall_site sy ir (face_l.trans low_face.symm) (coord_l.trans low_coord.symm)
  have reaches := recompute_connection axis_eq path
  rw [start] at reaches
  refine ⟨v,?_,coord_r,Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ low_le)) reaches⟩
  change (right.val.val.face.corner ∅) = z
  rw [face_r,line_start]

include sy ir in
/-- A negative link generator moves the origin by its inverse. -/
theorem wall_negative_step {a : Hyperplane X} (u : WallSite (D := D) (t := t) o a)
    {b : L} {z : Sheets X} (step : (cover X).edge b z (wallOrigin u))
    (off : axisOf step ∉ D) (comm : E (color X a) b) :
    ∃ v : WallSite (D := D) (t := t) o a,
      wallOrigin v = z ∧ coordinate v.val.val = coordinate u.val.val*(gen E b)⁻¹ ∧ WallConnected u v := by
  obtain ⟨q,edge,axis_eq,low,low_face,low_coord,low_le⟩ := lower_wall_line sy ir u
  obtain ⟨w,wq,zw⟩ := ((cover X).corners (color X a) b comm).pn edge step
  have aligned : axisOf zw = a :=
    (parallel X true true (color X a) b (Or.inl comm) zw.choose step.choose wq.choose edge.choose).trans axis_eq
  have off_a : axisOf zw ∉ D := fun h =>
    Finset.disjoint_left.mp u.val.property.1 u.property (aligned ▸ h)
  have phase_z : ∀ j ∈ D,z.2 j = t j := by
    intro j hj
    have take : (wallOrigin u).2 = z.2 + unit X (axisOf step) := step.choose_spec
    have same := (toggle_inverse X (h := axisOf step)).mp take
    have no : j ≠ axisOf step := fun q => off (q ▸ hj)
    rw [same]
    simpa only [Pi.add_apply,unit,ite_eq_right no,add_zero] using wallOrigin_phase u j hj
  obtain ⟨left,right,face_l,face_r,coord_l,coord_r,path⟩ :=
    parallel_wall_lifts sy ir comm zw step wq edge off_a off
      ((coordinate_path u.val.val).minus b step) phase_z
  let v := resetAxis aligned left
  have ends : resetAxis aligned right = low := by
    apply same_wall_site sy ir (u := resetAxis aligned right) (v := low) (face_r.trans low_face.symm)
    exact coord_r.trans ((inv_mul_cancel_right _ _).trans low_coord.symm)
  have reaches := recompute_connection aligned path
  rw [ends] at reaches
  refine ⟨v,?_,coord_l,Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ low_le)) (Relation.EqvGen.symm _ _ reaches)⟩
  change (left.val.val.face.corner ∅) = z
  rw [face_l,line_start]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_positive_step
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_negative_step
