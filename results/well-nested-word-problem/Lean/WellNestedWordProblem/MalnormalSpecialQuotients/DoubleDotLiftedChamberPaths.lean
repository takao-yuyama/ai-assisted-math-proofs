import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChamberCoordinates

/-! A cut path in the developed vertex graph lifts to the flat
black face order. Each signed edge is realized by its original
cube and its two vertex faces. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotLiftedChamberPaths : DecidableEq (Hyperplane X) := Classical.decEq _
variable {o : Sheets X} {D : Finset (Hyperplane X)} {t : Mask X}

private theorem corner_sheet (C : Cube X) : (C.corner ∅).2 = C.sheet := by
  simp only [Cube.corner,bits_empty,add_zero]

abbrev FlatConnected (u v : FlatSite o D t) :=
  Relation.EqvGen (fun a b : FlatSite o D t => a ≤ b) u v

abbrev vertexLift {p : Sheets X} {g : Artin E} (r : Path (cover X) o g p)
    (phase : ∀ j ∈ D,p.2 j = t j) : FlatSite o D t :=
  ⟨⟨vertex p,Groupoid.inv (all_labels r).choose⟩,Finset.disjoint_empty_left _,phase⟩

@[simp] theorem coordinate_vertexLift {p : Sheets X} {g : Artin E}
    (r : Path (cover X) o g p) (phase : ∀ j ∈ D,p.2 j = t j) :
    coordinate (vertexLift r phase).val = g := by
  change (word (Groupoid.inv (all_labels r).choose))⁻¹ = g
  rw [word_inv,inv_inv,(all_labels r).choose_spec]

private theorem at_empty_corner (C : Cube X) :
    word (incidence (C.vertex_face (s := ∅) (Finset.empty_subset _))) = 1 := by
  let f := C.vertex_face (s := ∅) (Finset.empty_subset _)
  have k : offset f = ∅ := unique_offset f (vertex_corner (C.corner ∅))
  change word (incidence f) = _
  rw [word_face]
  simpa only [k] using C.product_empty

variable [Finite L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
theorem lift_eq_of_face_coordinate {u v : Site (Foot o)} (face : u.face = v.face)
    (coord : coordinate u = coordinate v) : u = v := by
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  change x = y at face
  subst y
  have eq : p = q := word_injective_from_foot sy ir o (inv_injective coord)
  cases eq
  rfl

include sy ir in
private theorem start_from_corner (u : FlatSite o D t) :
    FlatConnected u (vertexLift (coordinate_path u.val) (fun j hj => by
      rw [corner_sheet]
      exact u.property.2 j hj)) := by
  apply Relation.EqvGen.symm
  apply Relation.EqvGen.rel
  apply (le_iff_coordinates sy ir _ _).mpr
  refine ⟨u.val.face.vertex_face (s := ∅) (Finset.empty_subset _),?_⟩
  rw [coordinate_vertexLift]
  change coordinate u.val = coordinate u.val *
    (word (incidence (u.val.face.vertex_face (s := ∅) (Finset.empty_subset _))))⁻¹
  rw [at_empty_corner,inv_one,mul_one]

include sy ir in
private theorem positive_lift {a : L} {p q : Sheets X} {g : Artin E}
    (r : Path (cover X) o g p) (edge : (cover X).edge a p q)
    (miss : axisOf edge ∉ D) (beginning : ∀ j ∈ D,p.2 j = t j)
    (finish : ∀ j ∈ D,q.2 j = t j) :
    FlatConnected (vertexLift r beginning) (vertexLift (r.plus a edge) finish) := by
  let u := vertexLift r beginning
  let v := vertexLift (r.plus a edge) finish
  let C := line edge
  let left := initial_face edge
  let right := final_face edge
  let z : FlatSite o D t := ⟨⟨C,u.val.route ≫ incidence left⟩,
    Finset.disjoint_singleton_left.mpr miss,beginning⟩
  have left_word : word (incidence left) = 1 := by
    have off : offset left = ∅ := unique_offset left ((vertex_corner p).trans (line_start edge).symm)
    rw [word_face]
    simpa only [off] using C.product_empty
  have right_word : word (incidence right) = gen E a := by
    have off : offset right = {axisOf edge} := unique_offset right ((vertex_corner q).trans (line_end edge).symm)
    rw [word_face]
    simp only [off,product]
    exact Finset.noncommProd_singleton ..
  have at_z : coordinate z.val = g := by
    change (word (Groupoid.inv (all_labels r).choose ≫ incidence left))⁻¹ = g
    rw [word_comp,left_word,one_mul]
    exact coordinate_vertexLift r beginning
  have uz : u ≤ z := ⟨left,rfl⟩
  have vz : v ≤ z := by
    apply (le_iff_coordinates sy ir _ _).mpr
    refine ⟨right,?_⟩
    change coordinate z.val = coordinate (vertexLift (r.plus a edge) finish).val * (word (incidence right))⁻¹
    rw [at_z,coordinate_vertexLift,right_word,mul_inv_cancel_right]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ uz)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ vz))

include sy ir in
private theorem follows_cut_path {x y : V} {g : Artin E}
    (p : Path (CutLocal.cut X (D : Set (Hyperplane X))) x g y)
    {s : Mask X} {b : Artin E} (start : Path (cover X) o b (x,s))
    (start_phase : ∀ j ∈ D,s j = t j) :
    ∃ (u : Mask X) (k : Artin E) (end_path : Path (cover X) o k (y,u))
      (end_phase : ∀ j ∈ D,u j = t j),
      k = b*g ∧ FlatConnected (vertexLift start start_phase) (vertexLift end_path end_phase) := by
  induction p with
  | nil =>
    exact ⟨s,b,start,start_phase,(mul_one b).symm,Relation.EqvGen.refl _⟩
  | @plus v y g a _ step ih =>
    obtain ⟨u,k,prior,phase,hk,reaches⟩ := ih
    obtain ⟨e,excluded⟩ := step
    let wall_ := wall X a e
    let w := u + unit X wall_
    let edge : (cover X).edge a (v,u) (y,w) := ⟨e,rfl⟩
    have stays : ∀ j ∈ D,w j = t j := by
      intro j hj
      have diff : j ≠ wall_ := fun eq => excluded (show wall_ ∈ (D : Set _) from eq ▸ hj)
      simpa only [w,Pi.add_apply,unit,ite_eq_right diff,add_zero] using phase j hj
    exact ⟨w,k*gen E a,prior.plus a edge,stays,by rw [hk,mul_assoc],
      Relation.EqvGen.trans _ _ _ reaches (positive_lift sy ir prior edge excluded phase stays)⟩
  | @minus v y g a _ step ih =>
    obtain ⟨u,k,prior,phase,hk,reaches⟩ := ih
    obtain ⟨e,excluded⟩ := step
    let wall_ := wall X a e
    let w := u + unit X wall_
    let edge : (cover X).edge a (y,w) (v,u) := ⟨e,(toggle_inverse X (h := wall_)).mp rfl⟩
    have stays : ∀ j ∈ D,w j = t j := by
      intro j hj
      have diff : j ≠ wall_ := fun eq => excluded (show wall_ ∈ (D : Set _) from eq ▸ hj)
      simpa only [w,Pi.add_apply,unit,ite_eq_right diff,add_zero] using phase j hj
    let past := prior.minus a edge
    have lifted := positive_lift sy ir past edge excluded stays phase
    have eq : vertexLift (past.plus a edge) phase = vertexLift prior phase := by
      apply Subtype.ext
      refine lift_eq_of_face_coordinate sy ir (u := (vertexLift (past.plus a edge) phase).val)
        (v := (vertexLift prior phase).val) rfl ?_
      exact (coordinate_vertexLift _ _).trans
        ((inv_mul_cancel_right k (gen E a)).trans (coordinate_vertexLift _ _).symm)
    rw [eq] at lifted
    exact ⟨w,k*(gen E a)⁻¹,past,stays,by rw [hk,mul_assoc],
      Relation.EqvGen.trans _ _ _ reaches (Relation.EqvGen.symm _ _ lifted)⟩

include sy ir in
/-- The cut graph and the lifted flat face order have exactly the
same connected components at their Artin coordinates. -/
theorem flat_component_iff_cut_path (u v : FlatSite o D t) :
    FlatConnected u v ↔
      Path (CutLocal.cut X (D : Set (Hyperplane X))) (u.val.face.corner ∅).1
        ((coordinate u.val)⁻¹ * coordinate v.val) (v.val.face.corner ∅).1 := by
  refine ⟨cut_path_of_flat_component sy ir,?_⟩
  intro path
  let U := u.val.face.corner ∅
  let V' := v.val.face.corner ∅
  have sheet_u (j : Hyperplane X) (hj : j ∈ D) : U.2 j = t j := by
    rw [corner_sheet]; exact u.property.2 j hj
  have sheet_v (j : Hyperplane X) (hj : j ∈ D) : V'.2 j = t j := by
    rw [corner_sheet]; exact v.property.2 j hj
  obtain ⟨s,k,r,phase,hk,reach⟩ :=
    follows_cut_path sy ir path (coordinate_path u.val) sheet_u
  have key : k = coordinate v.val := hk.trans (mul_inv_cancel_left ..)
  have path_same : (V'.1,s) = V' :=
    (actionHom (cover X) k).injective
      ((path_action (cover X) r).trans (path_action (cover X) (key.symm ▸ coordinate_path v.val)).symm)
  have eq : vertexLift r phase = vertexLift (coordinate_path v.val) sheet_v := by
    apply Subtype.ext
    refine lift_eq_of_face_coordinate sy ir (u := (vertexLift r phase).val)
      (v := (vertexLift (coordinate_path v.val) sheet_v).val) (congrArg vertex path_same) ?_
    exact (coordinate_vertexLift _ _).trans (key.trans (coordinate_vertexLift _ _).symm)
  rw [eq] at reach
  exact Relation.EqvGen.trans _ _ _ (start_from_corner sy ir u)
    (Relation.EqvGen.trans _ _ _ reach (Relation.EqvGen.symm _ _ (start_from_corner sy ir v)))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.flat_component_iff_cut_path
