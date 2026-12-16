import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallSupportedOrder
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSupportedVertices
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCompleteCubes

/-! A lower supported cube in a black carrier thickens in the
cutting direction. The two constructions identify the face orders. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallThickening : DecidableEq (Hyperplane X) := Classical.decEq _
variable (b : EdgeCarrierLabel (D := D) (t := t) o a)

theorem black_coordinates_inside : blackCoordinates o a b ⊆ sites X o := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

private abbrev Supported := Stage.SupportedCubes (blackCoordinates o a b) (X := X) (o,0)

private theorem in_carrier (x : blackCoordinates o a b) :
    Stage.SupportedCubes.physical (black_coordinates_inside b) x ∈ edgeCarrier o a b := by
  obtain ⟨y,hy,same⟩ := x.property
  have eq : y = Stage.SupportedCubes.physical (black_coordinates_inside b) x := Subtype.ext same
  exact eq ▸ hy

private theorem sheet_in_phase (C : Supported b) (s : Finset (Hyperplane X)) (hs : s ⊆ C.val.face.axes)
    {j : Hyperplane X} (hj : j ∈ D) : (C.val.face.corner s).2 j = t j := by
  let x := Stage.SupportedCubes.coordinateAt C s hs
  rw [←Stage.SupportedCubes.physical_corner (black_coordinates_inside b) C s hs]
  exact CutLocal.in_phase X o (D : Set (Hyperplane X)) t b.val.1 (in_carrier b x).1 j hj

private theorem axis_not_cut (C : Supported b) (k : Hyperplane X) (hk : k ∈ C.val.face.axes) : k ∉ D := by
  intro cut
  have base : C.val.face.sheet k = t k := by
    simpa only [Cube.corner,bits_empty,add_zero] using sheet_in_phase b C ∅ (Finset.empty_subset _) cut
  have moved : (C.val.face.sheet + bits X {k}) k = t k :=
    sheet_in_phase b C {k} (Finset.singleton_subset_iff.mpr hk) cut
  simp only [Pi.add_apply,bits,Finset.mem_singleton_self,ite_true,←base] at moved
  have bad := add_left_cancel (moved.trans (add_zero _).symm)
  exact one_ne_zero bad

private theorem axis_in_link (C : Supported b) (k : Hyperplane X) (hk : k ∈ C.val.face.axes) :
    ArtinWords.link E (color X a) (color X k) := by
  let x := Stage.SupportedCubes.coordinateAt C ∅ (Finset.empty_subset _)
  let y := Stage.SupportedCubes.coordinateAt C {k} (Finset.singleton_subset_iff.mpr hk)
  have unit_step : C.val.face.product {k} (Finset.singleton_subset_iff.mpr hk) = gen E (color X k) :=
    Finset.noncommProd_singleton ..
  have read :
      (Stage.SupportedCubes.physical (black_coordinates_inside b) y).val =
        (Stage.SupportedCubes.physical (black_coordinates_inside b) x).val * gen E (color X k) := by
    change coordinate C.val * C.val.face.product {k} _ =
      coordinate C.val * C.val.face.product ∅ _ * gen E (color X k)
    rw [product_empty,mul_one,unit_step]
  exact (wall_origin_positive_edge b _ _ (in_carrier b x) (in_carrier b y) _ read).choose_spec.2

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
/-- Add the actual wall direction, with the same initial corner
and Artin coordinate as the supported cube. -/
theorem supported_has_wall_lift (C : Supported b) :
    ∃ u : WallComponent b, wallBottom u.val = C.val := by
  let B := C.val.face
  let x := Stage.SupportedCubes.coordinateAt C ∅ (Finset.empty_subset _)
  let px := Stage.SupportedCubes.physical (black_coordinates_inside b) x
  let witness := b.property.choose
  have place : (QuotientGroup.mk px.val : Index E (color X a)) = wallPosition o a witness :=
    (in_carrier b x).2.trans (congrArg Prod.snd b.property.choose_spec).symm
  obtain ⟨y,at_wall,tag⟩ := edge_of_wall_position o witness px place
  have corner : proj X o px = B.point ∅ :=
    congrArg Prod.fst (Stage.SupportedCubes.physical_corner (black_coordinates_inside b) C ∅ (Finset.empty_subset _))
  have ha : ∃ y,(refined X).edge a (B.point ∅) y :=
    ⟨y,corner ▸ (show (refined X).edge a (proj X o px) y from ⟨at_wall,tag⟩)⟩
  have off_cut : a ∉ D := fun h => Finset.disjoint_left.mp witness.val.property.1 witness.property h
  have no_axis : a ∉ B.axes := fun h => (axis_in_link b C a h).elim (ir _) (ir _)
  have more : ∀ j ∈ insert a B.axes, ∃ y,(refined X).edge j (B.point ∅) y := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|old
    · exact ha
    · exact ⟨_,B.edges ∅ (Finset.empty_subset _) j old (Finset.notMem_empty _)⟩
  have commute : ∀ j ∈ insert a B.axes, ∀ k ∈ insert a B.axes,j ≠ k → adj X j k := by
    intro j hj k hk diff
    rcases Finset.mem_insert.mp hj with rfl|oldj
    · rcases Finset.mem_insert.mp hk with rfl|oldk
      · exact (diff rfl).elim
      · exact (axis_in_link b C k oldk).elim id (sy _ _)
    · rcases Finset.mem_insert.mp hk with rfl|oldk
      · exact (axis_in_link b C j oldj).elim (sy _ _) id
      · exact B.comm j oldj k oldk diff
  let thick := ofPositiveDirections (insert a B.axes) commute (B.point ∅) more B.sheet
  have same : thick.corner ∅ = B.corner ∅ := by
    calc
      thick.corner ∅ = (B.point ∅,B.sheet) := of_positive_directions_initial _ _ _ _ _
      _ = B.corner ∅ := by rw [Cube.corner,bits_empty,add_zero]
  obtain ⟨u,face,coord⟩ := site_for_coordinate thick (same.symm ▸ coordinate_path C.val)
  have axes : u.face.axes = insert a B.axes := congrArg Cube.axes face
  have fixed : u.face.sheet = B.sheet := by
    rw [face]
    rfl
  have flat : Disjoint u.face.axes D ∧ ∀ j ∈ D,u.face.sheet j = t j := by
    constructor
    · rw [axes,Finset.disjoint_left]
      intro j hj off
      rcases Finset.mem_insert.mp hj with rfl|old
      · exact off_cut off
      · exact axis_not_cut b C j old off
    · intro j hj
      rw [fixed]
      simpa only [Cube.corner,bits_empty,add_zero] using sheet_in_phase b C ∅ (Finset.empty_subset _) hj
  let T : WallSite (D := D) (t := t) o a := ⟨⟨u,flat⟩,axes.symm ▸ Finset.mem_insert_self _ _⟩
  have physical : physicalSite o T.val = px := by
    apply Subtype.ext
    change coordinate u = coordinate C.val * B.product ∅ _
    rw [coord,product_empty,mul_one]
  have lbl : edgeLabel o a T = b := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change CutLocal.label X o (D : Set (Hyperplane X)) (physicalSite o T.val) = b.val.1.val
      rw [physical]
      exact (in_carrier b x).1
    · change (QuotientGroup.mk (physicalSite o T.val).val : Index E (color X a)) = b.val.2
      rw [physical]
      exact (in_carrier b x).2
  have shape : (wallBottom T).face.axes = B.axes := by
    rw [wall_bottom_axes]
    change u.face.axes.erase a = B.axes
    rw [axes]
    ext j
    by_cases same : j = a <;> simp [same,no_axis]
  refine ⟨⟨T,lbl⟩,lifted_cube_eq_of_axes_coordinate sy ir _ _ shape ?_⟩
  exact (wall_bottom_coordinate T).trans coord

/-- A black component and its convex supported lower cubes have
isomorphic actual face orders. -/
def wallSupportedOrderIso : WallComponent b ≃o Supported b where
  toEquiv := Equiv.ofBijective (wallToSupported sy ir b) (by
    constructor
    · intro x y eq
      have lo : wallBottom x.val ≤ wallBottom y.val := le_of_eq (congrArg Subtype.val eq)
      have hi : wallBottom y.val ≤ wallBottom x.val := le_of_eq (congrArg Subtype.val eq.symm)
      have bottom := (wall_bottom_le_iff sy ir _ _).mp lo
      have top := (wall_bottom_le_iff sy ir _ _).mp hi
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply lifted_cube_eq_of_axes_coordinate sy ir
      · exact Finset.Subset.antisymm ((le_iff_coordinates sy ir _ _).mp bottom).choose.choose_spec.2.2.1
          ((le_iff_coordinates sy ir _ _).mp top).choose.choose_spec.2.2.1
      · exact (wall_bottom_coordinate x.val).symm.trans
          ((congrArg (fun u => coordinate u.val) eq).trans (wall_bottom_coordinate y.val))
    · intro C
      obtain ⟨u,eq⟩ := supported_has_wall_lift b sy ir C
      exact ⟨u,Subtype.ext eq⟩)
  map_rel_iff' := wall_bottom_le_iff sy ir _ _

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wallSupportedOrderIso
