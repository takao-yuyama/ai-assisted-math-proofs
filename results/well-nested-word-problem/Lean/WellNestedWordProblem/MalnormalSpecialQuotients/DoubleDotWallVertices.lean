import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAttachedFaces
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalPathUniqueness

/-! The points of a physical black carrier have canonical
one-dimensional representatives in the lifted wall face order. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}

/-- The wall face consists of one edge in the cutting direction. -/
def WallVertex (u : WallSite (D := D) (t := t) o a) : Prop :=
  ∃ x y : Sheets X, ∃ e : (cover X).edge (color X a) x y, u.val.val.face = line e

omit [Fintype L] [Finite V] in
theorem line_eq_of_initial {b : L} {p q v w : Sheets X}
    (source : p = v) (e : (cover X).edge b p q) (f : (cover X).edge b v w) : line e = line f := by
  subst v
  have target := ((cover X).injective_edges b).next e f
  subst w
  rfl

/-- One-dimensional wall faces are determined by their developed
coordinate. -/
theorem wall_vertices_eq (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {u v : WallSite (D := D) (t := t) o a} (hu : WallVertex u) (hv : WallVertex v)
    (position : coordinate u.val.val = coordinate v.val.val) : u = v := by
  obtain ⟨x,y,left,face_u⟩ := hu
  obtain ⟨z,w,right,face_v⟩ := hv
  have left_start : u.val.val.face.corner ∅ = x := (congrArg (fun C : Cube X => C.corner ∅) face_u).trans (line_start left)
  have right_start : v.val.val.face.corner ∅ = z := (congrArg (fun C : Cube X => C.corner ∅) face_v).trans (line_start right)
  have same : u.val.val.face.corner ∅ = v.val.val.face.corner ∅ :=
    path_end_unique (cover X) (coordinate_path u.val.val) (position.symm ▸ coordinate_path v.val.val)
  have eq : x = z := left_start.symm.trans (same.trans right_start)
  have faces := face_u.trans ((line_eq_of_initial eq left right).trans face_v.symm)
  exact Subtype.ext (Subtype.ext (lift_eq_of_face_coordinate sy ir faces position))

/-- Every developed origin has its unique wall vertex, with the
same black component label. -/
theorem wall_vertex_over_origin (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (b : EdgeCarrierLabel (D := D) (t := t) o a) (x : sites X o) (inside : x ∈ edgeCarrier o a b) :
    ∃! u : WallSite (D := D) (t := t) o a, WallVertex u ∧
      edgeLabel o a u = b ∧ physicalSite o u.val = x := by
  obtain ⟨_,⟨u,rfl⟩⟩ := b
  obtain ⟨y,k,read⟩ := edge_of_wall_position o u x inside.2
  let x₀ := (proj X o x,CutLocal.sheet X o x)
  let y₀ := (y,x₀.2+unit X a)
  let e : (cover X).edge (color X a) x₀ y₀ := ⟨k,by
    change x₀.2+unit X a = x₀.2+unit X (wall X _ k)
    rw [read]⟩
  obtain ⟨v,lab,face,coord⟩ := wall_site_for_edge (edgeLabel o a u) inside e read
  have line_ : WallVertex v := ⟨x₀,y₀,e,face⟩
  refine ⟨v,⟨line_,lab,Subtype.ext coord⟩,?_⟩
  rintro w ⟨wall_,_,vert⟩
  exact wall_vertices_eq sy ir wall_ line_ ((congrArg Subtype.val vert).trans coord.symm)

/-- Taking a lower edge commutes with taking the canonical
one-dimensional representative of the developed origin. -/
theorem wall_vertex_below (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (u v : WallSite (D := D) (t := t) o a) (line_ : WallVertex v)
    (position : coordinate v.val.val = coordinate u.val.val) : v ≤ u := by
  obtain ⟨y,e,_,w,face,coord,sub⟩ := lower_wall_line sy ir u
  have h : v = w := wall_vertices_eq sy ir line_ ⟨_,y,e,face⟩ (position.trans coord.symm)
  exact h.symm ▸ sub

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_vertex_over_origin
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_vertex_below
