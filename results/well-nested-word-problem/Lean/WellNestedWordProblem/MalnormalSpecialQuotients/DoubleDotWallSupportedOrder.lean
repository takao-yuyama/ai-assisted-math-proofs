import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedSubfaces
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedSupportedOrder
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallVertexSquares
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotContactConvexity

/-! Forgetting the common cutting direction maps the black wall
component to the face order on its convex set of origins. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallSupportedOrder : DecidableEq (Hyperplane X) := Classical.decEq _

abbrev WallComponent (b : EdgeCarrierLabel (D := D) (t := t) o a) :=
  {u : WallSite (D := D) (t := t) o a // edgeLabel o a u = b}

theorem edge_label_of_wall_le (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {u v : WallSite (D := D) (t := t) o a} (h : u ≤ v) :
    edgeLabel o a u = edgeLabel o a v := by
  obtain ⟨cut_,wall_⟩ := (wall_component_iff_labels sy ir u v).mp (.rel _ _ h)
  exact Subtype.ext (Prod.ext cut_ wall_)

omit [Fintype L] [Finite V] in
/-- The lower face to which a developed wall cube projects. -/
def wallBottom (u : WallSite (D := D) (t := t) o a) : Site (Foot (X := X) (o,0)) :=
  liftedFaceAt u.val.val (Finset.erase_subset a _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)

omit [Fintype L] [Finite V] in
theorem wall_bottom_axes (u : WallSite (D := D) (t := t) o a) :
    (wallBottom u).face.axes = u.val.val.face.axes.erase a := rfl

omit [Fintype L] [Finite V] in
theorem wall_bottom_coordinate (u : WallSite (D := D) (t := t) o a) :
    coordinate (wallBottom u) = coordinate u.val.val := by
  unfold wallBottom
  rw [lifted_face_at_coordinate,product_empty,mul_one]

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (b : EdgeCarrierLabel (D := D) (t := t) o a)

/-- The lower face has every corner in the wall carrier. -/
def wallToSupported (u : WallComponent b) : Stage.SupportedCubes (blackCoordinates o a b) (X := X) (o,0) := by
  refine ⟨wallBottom u.val,?_⟩
  intro s hs
  have trimmed : s ⊆ u.val.val.val.face.axes.erase a := hs
  have sub : s ⊆ u.val.val.val.face.axes := trimmed.trans (Finset.erase_subset _ _)
  have off : a ∉ s := fun h => (Finset.mem_erase.mp (trimmed h)).1 rfl
  let c := flatFaceAt u.val.val (Finset.singleton_subset_iff.mpr u.val.property) sub
    (Finset.disjoint_singleton_right.mpr off)
  let k : WallSite (D := D) (t := t) o a := ⟨c,Finset.mem_singleton_self _⟩
  have incl : k ≤ u.val :=
    lifted_face_at_le u.val.val.val (Finset.singleton_subset_iff.mpr u.val.property) sub
      (Finset.disjoint_singleton_right.mpr off)
  have label := (edge_label_of_wall_le sy ir incl).trans u.property
  refine ⟨physicalSite o k.val,?_ ,?_⟩
  · exact label ▸ (wall_carrier_contains_origin o k : physicalSite o k.val ∈ edgeCarrier o a (edgeLabel o a k))
  · change coordinate k.val.val = coordinate (wallBottom u.val) * (wallBottom u.val).face.product s hs
    rw [wall_bottom_coordinate]
    exact lifted_face_at_coordinate u.val.val.val (Finset.singleton_subset_iff.mpr u.val.property) sub
      (Finset.disjoint_singleton_right.mpr off)

include sy ir in
private theorem le_of_axes_offset (u v : Site (Foot (X := X) (o,0)))
    (sub : u.face.axes ⊆ v.face.axes) {s : Finset (Hyperplane X)} (hs : s ⊆ v.face.axes)
    (apart : Disjoint s u.face.axes)
    (read : coordinate u = coordinate v * v.face.product s hs) : u ≤ v := by
  let k := liftedFaceAt v sub hs apart
  have heq : u = k := lifted_cube_eq_of_axes_coordinate sy ir _ _ rfl
    (read.trans (lifted_face_at_coordinate v sub hs apart).symm)
  exact heq.symm ▸ lifted_face_at_le v sub hs apart

include sy ir in
/-- Deleting the common axis preserves and reflects all actual lifted face incidences. -/
theorem wall_bottom_le_iff (u v : WallSite (D := D) (t := t) o a) :
    wallBottom u ≤ wallBottom v ↔ u ≤ v := by
  constructor
  · intro h
    obtain ⟨f,read⟩ := (le_iff_coordinates sy ir _ _).mp h
    have sub : u.val.val.face.axes ⊆ v.val.val.face.axes := by
      intro j hj
      by_cases eq : j = a
      · exact eq.symm ▸ v.property
      · exact (Finset.mem_erase.mp (f.choose_spec.2.2.1 (Finset.mem_erase.mpr ⟨eq,hj⟩))).2
    let hs := (offset_sub f).trans (Finset.erase_subset a v.val.val.face.axes)
    have apart : Disjoint (offset f) u.val.val.face.axes := by
      rw [Finset.disjoint_left]
      intro j in_offset in_axes
      have no := (Finset.mem_erase.mp (offset_sub f in_offset)).1
      exact Finset.disjoint_left.mp f.choose_spec.2.1 in_offset (Finset.mem_erase.mpr ⟨no,in_axes⟩)
    apply le_of_axes_offset sy ir _ _ sub hs apart
    rw [wall_bottom_coordinate,wall_bottom_coordinate,word_face] at read
    calc
      coordinate u.val.val =
          (coordinate u.val.val * ((wallBottom v).face.product (offset f) (offset_sub f))⁻¹) *
            (wallBottom v).face.product (offset f) (offset_sub f) := (inv_mul_cancel_right _ _).symm
      _ = coordinate v.val.val * v.val.val.face.product (offset f) hs := by
        rw [←read]
        rfl
  · intro h
    obtain ⟨f,read⟩ := (le_iff_coordinates sy ir _ _).mp
      (show u.val.val ≤ v.val.val from h)
    have sub : (wallBottom u).face.axes ⊆ (wallBottom v).face.axes := by
      intro j hj
      obtain ⟨no,mem⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨no,f.choose_spec.2.2.1 mem⟩
    have hs : offset f ⊆ (wallBottom v).face.axes := by
      intro j hj
      have no : j ≠ a := fun eq =>
        Finset.disjoint_left.mp f.choose_spec.2.1 hj (eq.symm ▸ u.property)
      exact Finset.mem_erase.mpr ⟨no,offset_sub f hj⟩
    apply le_of_axes_offset sy ir _ _ sub hs (f.choose_spec.2.1.mono_right (Finset.erase_subset a _))
    rw [wall_bottom_coordinate,wall_bottom_coordinate]
    rw [word_face] at read
    calc
      coordinate u.val.val =
          (coordinate u.val.val * (v.val.val.face.product (offset f) (offset_sub f))⁻¹) *
            v.val.val.face.product (offset f) (offset_sub f) := (inv_mul_cancel_right _ _).symm
      _ = coordinate v.val.val * (wallBottom v).face.product (offset f) hs := by
        rw [←read]
        rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_bottom_le_iff
