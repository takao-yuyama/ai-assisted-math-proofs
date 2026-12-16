import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSupportedVertices
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallUnitSteps

/-! Unit steps of the supported cube order have canonical
lifted edge cells. The edge of any cube gives that cell
below the cube at the corresponding two corners. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable {o : V} {S : Set (Artin E)}
variable (inside : S ⊆ sites X o)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSupportedUnitEdges : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Finite L] in
/-- The positive edge in the local cover with the specified unit
Artin displacement. -/
theorem coverStep (x y : S) (b : L) (hop : y.val = x.val*gen E b) :
    (cover X).edge b (physicalCorner inside x) (physicalCorner inside y) :=
  positive_edge_of_path _ b (by
    have path := CutLocal.between_sheet X o (physical inside x) (physical inside y)
    change Path (cover X) (physicalCorner inside x) (x.val⁻¹*y.val) (physicalCorner inside y) at path
    rwa [hop,inv_mul_cancel_left] at path)

omit [Finite L] in
private theorem lifted_edge (x y : S) (b : L) (hop : y.val = x.val*gen E b) :
    ∃ u : Site (Cube.Foot (X := X) (o,0)),
      u.face = Cube.line (coverStep inside x y b hop) ∧ Cube.coordinate u = x.val := by
  have path : Path (cover X) (o,0) x.val ((Cube.line (coverStep inside x y b hop)).corner ∅) :=
    (Cube.line_start _).symm ▸ CutLocal.lifted X o (physical inside x)
  exact Cube.site_for_coordinate _ path

/-- The canonical supported cell of a positive unit step. -/
def positiveEdge (x y : S) (b : L) (hop : y.val = x.val*gen E b) : SupportedCubes S (X := X) (o,0) := by
  let u := (lifted_edge inside x y b hop).choose
  let axis := Cube.axisOf (coverStep inside x y b hop)
  have face : u.face = Cube.line (coverStep inside x y b hop) := (lifted_edge inside x y b hop).choose_spec.1
  have coord : Cube.coordinate u = x.val := (lifted_edge inside x y b hop).choose_spec.2
  have axes : u.face.axes = {axis} := congrArg Cube.axes face
  refine ⟨u,?_⟩
  intro s contains
  rw [coord]
  have inside : s ⊆ {axis} := axes ▸ contains
  rcases s.eq_empty_or_nonempty with rfl | ⟨h,member⟩
  · rw [Cube.product_empty,mul_one]
    exact x.property
  · obtain rfl := Finset.mem_singleton.mp (inside member)
    obtain rfl : s = {axis} := Finset.Subset.antisymm inside (Finset.singleton_subset_iff.mpr member)
    have read : u.face.product {axis} contains = gen E b := Finset.noncommProd_singleton ..
    rw [read,←hop]
    exact y.property

omit [Finite L] in
theorem positive_edge_face (x y : S) (b : L) (hop : y.val = x.val*gen E b) :
    (positiveEdge inside x y b hop).val.face = Cube.line (coverStep inside x y b hop) :=
  (lifted_edge inside x y b hop).choose_spec.1

omit [Finite L] in
theorem positive_edge_coordinate (x y : S) (b : L) (hop : y.val = x.val*gen E b) :
    Cube.coordinate (positiveEdge inside x y b hop).val = x.val :=
  (lifted_edge inside x y b hop).choose_spec.2

omit [Finite L] [Finite V] in
private theorem same_axis {b : L} {p q r s : Sheets X} (first : p = r) (last : q = s)
    (e : (cover X).edge b p q) (f : (cover X).edge b r s) : Cube.axisOf e = Cube.axisOf f := by
  subst r
  subst s
  rfl

/-- Joining two corners of a cube by a positive step gives the
canonical unit edge below the original cube. -/
theorem positive_edge_below_corners (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (C : SupportedCubes S (X := X) (o,0)) (s : Finset (Hyperplane X)) (hs : s ⊆ C.val.face.axes)
    (h : Hyperplane X) (ha : h ∈ C.val.face.axes) (off : h ∉ s)
    (sub : insert h s ⊆ C.val.face.axes) :
    ∃ hop : (coordinateAt C (insert h s) sub).val = (coordinateAt C s hs).val * gen E (color X h),
      positiveEdge inside (coordinateAt C s hs) (coordinateAt C (insert h s) sub) (color X h) hop ≤ C := by
  let x := coordinateAt C s hs
  let y := coordinateAt C (insert h s) sub
  have hop : y.val = x.val*gen E (color X h) := by
    change Cube.coordinate C.val*C.val.face.product (insert h s) sub =
      (Cube.coordinate C.val*C.val.face.product s hs)*gen E (color X h)
    have e : C.val.face.product (insert h s) sub = C.val.face.product s hs * gen E (color X h) :=
      Finset.noncommProd_insert_of_notMem' _ _ _ _ off
    rw [e,mul_assoc]
  refine ⟨hop,?_⟩
  let raw := C.val.face.edge hs ha off
  let e := coverStep inside x y (color X h) hop
  let v := (positiveEdge inside x y (color X h) hop).val
  have first := physical_corner inside C s hs
  have last := physical_corner inside C (insert h s) sub
  have axis : Cube.axisOf e = h := (same_axis first last e raw).trans (C.val.face.edges s hs h ha off).choose_spec
  have geom : Cube.Face (Cube.line e) C.val.face :=
    Cube.line_face e C.val.face s hs h ha off axis first.symm last.symm
  have same : v.face = Cube.line e := positive_edge_face inside x y (color X h) hop
  have subface : Cube.Face v.face C.val.face := same.symm ▸ geom
  have initial : v.face.corner ∅ = C.val.face.corner s :=
    (congrArg (fun B : Cube X => B.corner ∅) same).trans ((Cube.line_start e).trans first)
  have word : Cube.word (Cube.incidence subface) = C.val.face.product s hs := by
    simp only [Cube.word_face,Cube.unique_offset subface initial]
  change v ≤ C.val
  apply (Cube.le_iff_coordinates sy ir v C.val).mpr
  refine ⟨subface,?_⟩
  have coord : Cube.coordinate v = x.val := positive_edge_coordinate inside x y (color X h) hop
  rw [word,coord]
  exact (mul_inv_cancel_right (Cube.coordinate C.val) (C.val.face.product s hs)).symm

/-- The two canonical endpoints of a positive unit edge occur
as its vertex faces. -/
theorem positive_edge_ends (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (x y : S) (b : L) (hop : y.val = x.val*gen E b) :
    vertex inside x ≤ positiveEdge inside x y b hop ∧ vertex inside y ≤ positiveEdge inside x y b hop := by
  let C := positiveEdge inside x y b hop
  let h := Cube.axisOf (coverStep inside x y b hop)
  have axes : C.val.face.axes = {h} := congrArg Cube.axes (positive_edge_face inside x y b hop)
  have read : Cube.coordinate C.val = x.val := positive_edge_coordinate inside x y b hop
  have sub₀ : ∅ ⊆ C.val.face.axes := Finset.empty_subset _
  have sub₁ : {h} ⊆ C.val.face.axes := axes.symm ▸ Finset.Subset.rfl
  have first : coordinateAt C ∅ sub₀ = x := by
    apply Subtype.ext
    change Cube.coordinate C.val*C.val.face.product ∅ sub₀ = x.val
    rw [Cube.product_empty,mul_one,read]
  have last : coordinateAt C {h} sub₁ = y := by
    apply Subtype.ext
    change Cube.coordinate C.val*C.val.face.product {h} sub₁ = y.val
    have unit : C.val.face.product {h} sub₁ = gen E b := Finset.noncommProd_singleton ..
    rw [read,unit,hop]
  exact ⟨(congrArg (fun z => vertex inside z ≤ C) first).mp (vertex_below_corner inside sy ir C ∅ sub₀),
    (congrArg (fun z => vertex inside z ≤ C) last).mp (vertex_below_corner inside sy ir C {h} sub₁)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes.positive_edge_below_corners
