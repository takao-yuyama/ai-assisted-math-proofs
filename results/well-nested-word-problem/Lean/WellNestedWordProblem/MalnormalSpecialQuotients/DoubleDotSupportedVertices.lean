import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedSupportedOrder
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalPathUniqueness

/-! Canonical lifted vertices are the anchors for the supported
cube order. Every corner of a supported cube has its actual
lifted vertex underneath that cube. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable {o : V} {S : Set (Artin E)}
variable (inside : S ⊆ sites X o)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSupportedVertices : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The developed site attached to a point of the specified set. -/
def physical (x : S) : sites X o := ⟨x.val,inside x.property⟩

def physicalCorner (x : S) : Sheets X :=
  (proj X o (physical inside x),CutLocal.sheet X o (physical inside x))

omit [Finite L] in
private theorem lifted_vertex (x : S) :
    ∃ u : Site (Cube.Foot (X := X) (o,0)),
      u.face = Cube.vertex (physicalCorner inside x) ∧ Cube.coordinate u = x.val := by
  have start : (Cube.vertex (physicalCorner inside x)).corner ∅ = physicalCorner inside x := Cube.vertex_corner _
  have p : Path (cover X) (o,0) x.val ((Cube.vertex (physicalCorner inside x)).corner ∅) :=
    start.symm ▸ CutLocal.lifted X o (physical inside x)
  exact Cube.site_for_coordinate _ p

/-- The actual lifted vertex at this coordinate. -/
def vertex (x : S) : SupportedCubes S (X := X) (o,0) := by
  let u := (lifted_vertex inside x).choose
  have face : u.face = Cube.vertex (physicalCorner inside x) := (lifted_vertex inside x).choose_spec.1
  have coord : Cube.coordinate u = x.val := (lifted_vertex inside x).choose_spec.2
  refine ⟨u,?_⟩
  intro s hs
  have empty_axes : u.face.axes = ∅ := congrArg Cube.axes face
  have empty : s = ∅ := Finset.subset_empty.mp (empty_axes ▸ hs)
  subst s
  rw [Cube.product_empty,mul_one,coord]
  exact x.property

omit [Finite L] in
theorem vertex_face (x : S) : (vertex inside x).val.face = Cube.vertex (physicalCorner inside x) :=
  (lifted_vertex inside x).choose_spec.1

omit [Finite L] in
theorem vertex_coordinate (x : S) : Cube.coordinate (vertex inside x).val = x.val :=
  (lifted_vertex inside x).choose_spec.2

/-- The developed coordinate of a specified corner of a supported cube. -/
def coordinateAt (C : SupportedCubes S (X := X) (o,0)) (axes : Finset (Hyperplane X))
    (in_axes : axes ⊆ C.val.face.axes) : S :=
  ⟨Cube.coordinate C.val * C.val.face.product axes in_axes,C.property axes in_axes⟩

omit [Finite L] in
theorem physical_corner (C : SupportedCubes S (X := X) (o,0)) (s : Finset (Hyperplane X))
    (hs : s ⊆ C.val.face.axes) : physicalCorner inside (coordinateAt C s hs) = C.val.face.corner s := by
  have lift : Path (cover X) (o,0) (coordinateAt C s hs).val (C.val.face.corner s) :=
    (Cube.coordinate_path C.val).append (C.val.face.in_cube s hs)
  exact path_end_unique (cover X) (CutLocal.lifted X o (physical inside (coordinateAt C s hs))) lift

/-- The actual supported vertex at any corner has its face
incidence into the original supported cube. -/
theorem vertex_below_corner (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (C : SupportedCubes S (X := X) (o,0)) (s : Finset (Hyperplane X)) (hs : s ⊆ C.val.face.axes) :
    vertex inside (coordinateAt C s hs) ≤ C := by
  let x := coordinateAt C s hs
  let v := (vertex inside x).val
  have corner : v.face = Cube.vertex (C.val.face.corner s) :=
    (vertex_face inside x).trans (congrArg Cube.vertex (physical_corner inside C s hs))
  have lower : Cube.Face v.face C.val.face := corner.symm ▸ C.val.face.vertex_face hs
  have initial : v.face.corner ∅ = C.val.face.corner s :=
    (congrArg (fun B : Cube X => B.corner ∅) corner).trans (Cube.vertex_corner _)
  have read : Cube.word (Cube.incidence lower) = C.val.face.product s hs := by
    simp only [Cube.word_face,Cube.unique_offset lower initial]
  change v ≤ C.val
  apply (Cube.le_iff_coordinates sy ir v C.val).mpr
  refine ⟨lower,?_⟩
  rw [read]
  change Cube.coordinate C.val = Cube.coordinate (vertex inside x).val*(C.val.face.product s hs)⁻¹
  rw [vertex_coordinate]
  exact (mul_inv_cancel_right (Cube.coordinate C.val) (C.val.face.product s hs)).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes.vertex_below_corner
