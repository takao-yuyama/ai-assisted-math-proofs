import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallOrigins
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSquareFaces

/-! Carrying one uncut hyperplane across a commuting edge is
an actual incidence path within the next black edge chamber.
The two carrier origins differ by the signed link generator. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotParallelWallPaths : DecidableEq (Hyperplane X) := Classical.decEq _
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X}

private abbrev liftFlatCube (C : Cube X) {g : Artin E}
    (walk : Path (cover X) (o,0) g (C.corner ∅))
    (apart : Disjoint C.axes D) (phase : ∀ j ∈ D,C.sheet j = t j) : FlatSite (o,0) D t :=
  ⟨⟨C,Groupoid.inv (all_labels walk).choose ≫ incidence (C.vertex_face (s := ∅) (Finset.empty_subset _))⟩,
    apart,phase⟩

private theorem liftFlatCube_coordinate (C : Cube X) {g : Artin E}
    (walk : Path (cover X) (o,0) g (C.corner ∅))
    (apart : Disjoint C.axes D) (phase : ∀ j ∈ D,C.sheet j = t j) :
    coordinate (liftFlatCube C walk apart phase).val = g := by
  let first := C.vertex_face (s := ∅) (Finset.empty_subset _)
  have read : word (incidence first) = 1 := by
    have off := unique_offset first (vertex_corner (C.corner ∅))
    rw [word_face]
    simpa only [off] using C.product_empty
  change (word (Groupoid.inv (all_labels walk).choose ≫ incidence first))⁻¹ = g
  rw [word_comp,word_inv,(all_labels walk).choose_spec,read,one_mul,inv_inv]

private theorem phase_across_edge {b : L} {p q : Sheets X} (step : (cover X).edge b p q)
    (off : axisOf step ∉ D) (phase : ∀ j ∈ D,p.2 j = t j) :
    ∀ j ∈ D,q.2 j = t j := by
  intro j hj
  have no : j ≠ axisOf step := fun eq => off (eq ▸ hj)
  have read : q.2 = p.2 + unit X (axisOf step) := step.choose_spec
  rw [read]
  simpa only [Pi.add_apply,unit,ite_eq_right no,add_zero] using phase j hj

variable [Finite L] [Finite V]

/-- The two opposite wall edges of a lifted commuting square lie
below the same face in the flat black wall component. -/
theorem parallel_wall_upper
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {a b : L} (comm : E a b) {x y z w : Sheets X}
    (xy : (cover X).edge a x y) (xz : (cover X).edge b x z)
    (yw : (cover X).edge b y w) (zw : (cover X).edge a z w)
    (off_a : axisOf xy ∉ D) (off_b : axisOf xz ∉ D)
    {g : Artin E} (start : Path (cover X) (o,0) g x)
    (phase : ∀ j ∈ D,x.2 j = t j) :
    ∃ u v : WallSite (D := D) (t := t) o (axisOf xy),
      u.val.val.face = line xy ∧ v.val.val.face = line zw ∧
      coordinate u.val.val = g ∧ coordinate v.val.val = g*gen E b ∧
      ∃ square : WallSite (D := D) (t := t) o (axisOf xy),
        u ≤ square ∧ v ≤ square ∧
        square.val.val.face.axes = {axisOf xy,axisOf xz} ∧ coordinate square.val.val = g := by
  have different : a ≠ b := fun eq => ir b (eq ▸ comm)
  obtain ⟨C,axes,at_x,at_z,left,_,_,right⟩ :=
    positive_square_coordinates comm (sy a b comm) different xy xz yw zw
  have same_axis : axisOf zw = axisOf xy :=
    (parallel X true true a b (Or.inl comm) xy.choose xz.choose yw.choose zw.choose).symm
  have apart : Disjoint C.axes D := by
    rw [axes,Finset.disjoint_left]
    intro j h hd
    rcases Finset.mem_insert.mp h with rfl | h
    · exact off_a hd
    · obtain rfl := Finset.mem_singleton.mp h
      exact off_b hd
  have phaseC (j : Hyperplane X) (hj : j ∈ D) : C.sheet j = t j := by
    have initial : C.sheet = x.2 := by
      simpa only [Cube.corner,bits_empty,add_zero] using congrArg Prod.snd at_x
    rw [initial]
    exact phase j hj
  have phaseZ := phase_across_edge xz off_b phase
  let inLeft : Path (cover X) (o,0) g ((line xy).corner ∅) := (line_start xy).symm ▸ start
  let inRight : Path (cover X) (o,0) (g*gen E b) ((line zw).corner ∅) :=
    (line_start zw).symm ▸ start.plus b xz
  let inC : Path (cover X) (o,0) g (C.corner ∅) := at_x.symm ▸ start
  have off_z : axisOf zw ∉ D := fun h => off_a (same_axis ▸ h)
  have apart_u : Disjoint (line xy).axes D := Finset.disjoint_singleton_left.mpr off_a
  have apart_v : Disjoint (line zw).axes D := Finset.disjoint_singleton_left.mpr off_z
  let u : WallSite (D := D) (t := t) o (axisOf xy) :=
    ⟨liftFlatCube (line xy) inLeft apart_u phase,by
      change axisOf xy ∈ {axisOf xy}
      exact Finset.mem_singleton_self _⟩
  let v : WallSite (D := D) (t := t) o (axisOf xy) :=
    ⟨liftFlatCube (line zw) inRight apart_v phaseZ,by
      change axisOf xy ∈ {axisOf zw}
      rw [same_axis]
      exact Finset.mem_singleton_self _⟩
  let s : WallSite (D := D) (t := t) o (axisOf xy) :=
    ⟨liftFlatCube C inC apart phaseC,by change axisOf xy ∈ C.axes; rw [axes]; simp⟩
  have g_u : coordinate u.val.val = g := liftFlatCube_coordinate (line xy) inLeft apart_u phase
  have g_v : coordinate v.val.val = g*gen E b := liftFlatCube_coordinate (line zw) inRight apart_v phaseZ
  have g_s : coordinate s.val.val = g := liftFlatCube_coordinate C inC apart phaseC
  have word_left : word (incidence left) = 1 := by
    have label := unique_offset left ((line_start xy).trans at_x.symm)
    rw [word_face]
    simpa only [label] using C.product_empty
  have word_right : word (incidence right) = gen E b := by
    have label := unique_offset right ((line_start zw).trans at_z.symm)
    rw [word_face]
    simp only [label,product]
    exact Finset.noncommProd_singleton ..
  have us : u ≤ s := by
    apply (le_iff_coordinates sy ir u.val.val s.val.val).mpr
    refine ⟨left,?_⟩
    change coordinate s.val.val = coordinate u.val.val * (word (incidence left))⁻¹
    rw [g_u,g_s,word_left,inv_one,mul_one]
  have vs : v ≤ s := by
    apply (le_iff_coordinates sy ir v.val.val s.val.val).mpr
    refine ⟨right,?_⟩
    change coordinate s.val.val = coordinate v.val.val * (word (incidence right))⁻¹
    rw [g_v,g_s,word_right,mul_inv_cancel_right]
  exact ⟨u,v,rfl,rfl,g_u,g_v,s,us,vs,axes,g_s⟩

/-- Two positive parallel edges belong to one lifted black edge
component when a commuting step along their origins avoids the
previous cuts. -/
theorem parallel_wall_lifts
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {a b : L} (comm : E a b) {x y z w : Sheets X}
    (xy : (cover X).edge a x y) (xz : (cover X).edge b x z)
    (yw : (cover X).edge b y w) (zw : (cover X).edge a z w)
    (off_a : axisOf xy ∉ D) (off_b : axisOf xz ∉ D)
    {g : Artin E} (start : Path (cover X) (o,0) g x)
    (phase : ∀ j ∈ D,x.2 j = t j) :
    ∃ u v : WallSite (D := D) (t := t) o (axisOf xy),
      u.val.val.face = line xy ∧ v.val.val.face = line zw ∧
      coordinate u.val.val = g ∧ coordinate v.val.val = g*gen E b ∧
      Relation.EqvGen (fun p q : WallSite (D := D) (t := t) o (axisOf xy) => p ≤ q) u v := by
  obtain ⟨u,v,left,right,at_u,at_v,square,first,second,_,_⟩ :=
    parallel_wall_upper sy ir comm xy xz yw zw off_a off_b start phase
  exact ⟨u,v,left,right,at_u,at_v,.trans _ _ _ (.rel _ _ first) (.symm _ _ (.rel _ _ second))⟩

/-- Every cube in a lifted black edge chamber joins its positive
line face without moving the Artin coordinate of the initial corner. -/
theorem lower_wall_line
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) {a : Hyperplane X}
    (u : WallSite (D := D) (t := t) o a) :
    ∃ q : Sheets X, ∃ e : (cover X).edge (color X a) (u.val.val.face.corner ∅) q,
      axisOf e = a ∧ ∃ v : WallSite (D := D) (t := t) o a,
        v.val.val.face = line e ∧ coordinate v.val.val = coordinate u.val.val ∧ v ≤ u := by
  let C := u.val.val.face
  let q := C.corner (insert a ∅)
  let edge := C.edge (Finset.empty_subset _) u.property (Finset.notMem_empty _)
  have axis_eq : axisOf edge = a := (C.edges ∅ (Finset.empty_subset _) a u.property (Finset.notMem_empty _)).choose_spec
  have off : axisOf edge ∉ D := fun h => Finset.disjoint_left.mp u.val.property.1 (axis_eq.symm ▸ u.property) h
  have beginning (j : Hyperplane X) (hj : j ∈ D) : (C.corner ∅).2 j = t j := by
    change (C.sheet+bits X ∅) j = t j
    rw [bits_empty,add_zero]
    exact u.val.property.2 j hj
  let r : Path (cover X) (o,0) (coordinate u.val.val) ((line edge).corner ∅) :=
    (line_start edge).symm ▸ coordinate_path u.val.val
  have disjoint_line : Disjoint (line edge).axes D := Finset.disjoint_singleton_left.mpr off
  let v : WallSite (D := D) (t := t) o a :=
    ⟨liftFlatCube (line edge) r disjoint_line beginning,by
      change a ∈ {axisOf edge}
      rw [axis_eq]
      exact Finset.mem_singleton_self _⟩
  have coord : coordinate v.val.val = coordinate u.val.val := liftFlatCube_coordinate (line edge) r disjoint_line beginning
  let f := line_face edge C ∅ (Finset.empty_subset _) a u.property (Finset.notMem_empty _) axis_eq rfl rfl
  have label : word (incidence f) = 1 := by
    have off' := unique_offset f (line_start edge)
    rw [word_face]
    simpa only [off'] using C.product_empty
  refine ⟨q,edge,axis_eq,v,rfl,coord,(le_iff_coordinates sy ir v.val.val u.val.val).mpr ⟨f,?_⟩⟩
  change coordinate u.val.val = coordinate v.val.val * (word (incidence f))⁻¹
  rw [coord,label,inv_one,mul_one]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.parallel_wall_upper
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.parallel_wall_lifts
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.lower_wall_line
