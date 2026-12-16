import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSupportedUnitEdges

/-! The four sides of a positive Artin square in a supported set
are actual edge faces of a common lifted square. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable {o : V} {S : Set (Artin E)}
variable (inside : S ⊆ sites X o)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSupportedSquares : DecidableEq (Hyperplane X) := Classical.decEq _

private theorem unit_edge_of_two_corners (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (C : SupportedCubes S (X := X) (o,0)) (s : Finset (Hyperplane X)) (hs : s ⊆ C.val.face.axes)
    (h : Hyperplane X) (ha : h ∈ C.val.face.axes) (off : h ∉ s) (sub : insert h s ⊆ C.val.face.axes)
    (x y : S) (b : L) (colour_ : color X h = b) (hop : y.val = x.val*gen E b)
    (first : coordinateAt C s hs = x) (last : coordinateAt C (insert h s) sub = y) :
    positiveEdge inside x y b hop ≤ C := by
  subst x
  subst y
  subst b
  exact (positive_edge_below_corners inside sy ir C s hs h ha off sub).choose_spec

private theorem four_subsets {A : Type} [DecidableEq A] (u v : A) (s : Finset A) (inside : s ⊆ {u,v}) :
    s = ∅ ∨ s = {u} ∨ s = {v} ∨ s = {u,v} := by
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
  · exact .inr (.inr (.inr (Finset.Subset.antisymm inside (Finset.insert_subset_iff.mpr
      ⟨hu,Finset.singleton_subset_iff.mpr hv⟩))))
  · right; left
    apply Finset.Subset.antisymm (fun i hi => ?_) (Finset.singleton_subset_iff.mpr hu)
    rcases Finset.mem_insert.mp (inside hi) with rfl | second
    · exact Finset.mem_singleton_self _
    · obtain rfl := Finset.mem_singleton.mp second
      exact False.elim (hv hi)
  · right; right; left
    apply Finset.Subset.antisymm (fun i hi => ?_) (Finset.singleton_subset_iff.mpr hv)
    rcases Finset.mem_insert.mp (inside hi) with rfl | second
    · exact False.elim (hu hi)
    · exact second
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    rcases Finset.mem_insert.mp (inside hi) with rfl | second
    · exact hu hi
    · obtain rfl := Finset.mem_singleton.mp second
      exact hv hi

/-- The four canonical lifted positive edges of two commuting
directions lie below the same supported lifted square. -/
theorem positive_square_roof (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (x y z w : S) (a b : L) (comm : E a b)
    (xy : y.val = x.val*gen E a) (xz : z.val = x.val*gen E b)
    (yw : w.val = y.val*gen E b) (zw : w.val = z.val*gen E a) :
    ∃ C : SupportedCubes S (X := X) (o,0),
      positiveEdge inside x y a xy ≤ C ∧ positiveEdge inside y w b yw ≤ C ∧
        positiveEdge inside x z b xz ≤ C ∧ positiveEdge inside z w a zw ≤ C := by
  let ea := coverStep inside x y a xy
  let eb := coverStep inside x z b xz
  let ec := coverStep inside y w b yw
  let ed := coverStep inside z w a zw
  let A := Cube.axisOf ea
  let B := Cube.axisOf eb
  have ne : a ≠ b := fun eq => ir b (eq ▸ comm)
  have distinct : A ≠ B := fun eq => ne (congrArg (color X) eq)
  obtain ⟨C,axes,start,_,_,_,_,_⟩ := Cube.positive_square_coordinates comm (sy _ _ comm) ne ea eb ec ed
  have lift : Path (cover X) (o,0) x.val (C.corner ∅) :=
    start.symm ▸ CutLocal.lifted X o (physical inside x)
  obtain ⟨u,face,coord⟩ := Cube.site_for_coordinate C lift
  have actual : u.face.axes = {A,B} := (congrArg Cube.axes face).trans axes
  have ha : A ∈ u.face.axes := by rw [actual]; exact Finset.mem_insert_self ..
  have hb : B ∈ u.face.axes := by rw [actual]; simp
  have all : {A,B} ⊆ u.face.axes := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have readAB (s : {A,B} ⊆ u.face.axes) : u.face.product {A,B} s = gen E a*gen E b := by
    have shape : ({A,B} : Finset _) = insert B {A} := Finset.pair_comm _ _
    have sub : insert B {A} ⊆ u.face.axes := shape ▸ s
    have no : B ∉ ({A} : Finset _) := by simpa only [Finset.mem_singleton] using distinct.symm
    calc
      u.face.product {A,B} s = u.face.product (insert B {A}) sub :=
        Finset.noncommProd_congr shape (fun _ _ => rfl) _
      _ = u.face.product {A} (Finset.singleton_subset_iff.mpr ha) * gen E b :=
        Finset.noncommProd_insert_of_notMem' _ _ _ _ no
      _ = gen E a*gen E b := by rw [show u.face.product {A} _ = gen E a from Finset.noncommProd_singleton ..]
  let U : SupportedCubes S (X := X) (o,0) := ⟨u,by
    intro s hs
    have sub : s ⊆ {A,B} := actual ▸ hs
    rcases four_subsets A B s sub with rfl | rfl | rfl | rfl
    · rw [coord,Cube.product_empty,mul_one]
      exact x.property
    · have read : u.face.product {A} hs = gen E a := Finset.noncommProd_singleton ..
      rw [coord,read,←xy]
      exact y.property
    · have read : u.face.product {B} hs = gen E b := Finset.noncommProd_singleton ..
      rw [coord,read,←xz]
      exact z.property
    · rw [coord,readAB,←mul_assoc,←xy,←yw]
      exact w.property⟩
  have first : coordinateAt U ∅ (Finset.empty_subset _) = x := by
    apply Subtype.ext
    change Cube.coordinate u*u.face.product ∅ _ = x.val
    rw [coord,Cube.product_empty,mul_one]
  have second : coordinateAt U {A} (Finset.singleton_subset_iff.mpr ha) = y := by
    apply Subtype.ext
    change Cube.coordinate u*u.face.product {A} _ = y.val
    rw [coord,show u.face.product {A} _ = gen E a from Finset.noncommProd_singleton ..,xy]
  have third : coordinateAt U {B} (Finset.singleton_subset_iff.mpr hb) = z := by
    apply Subtype.ext
    change Cube.coordinate u*u.face.product {B} _ = z.val
    rw [coord,show u.face.product {B} _ = gen E b from Finset.noncommProd_singleton ..,xz]
  have fourth : coordinateAt U {A,B} all = w := by
    apply Subtype.ext
    change Cube.coordinate u*u.face.product {A,B} _ = w.val
    rw [coord,readAB,←mul_assoc,←xy,yw]
  have upper : insert B ({A} : Finset _) ⊆ u.face.axes := Finset.insert_subset_iff.mpr
    ⟨hb,Finset.singleton_subset_iff.mpr ha⟩
  have fourth' : coordinateAt U (insert B {A}) upper = w := by
    have eq : coordinateAt U (insert B {A}) upper = coordinateAt U {A,B} all := by
      apply Subtype.ext
      exact congrArg (Cube.coordinate u * ·)
        (Finset.noncommProd_congr (Finset.pair_comm B A) (fun _ _ => rfl) _)
    exact eq.trans fourth
  refine ⟨U,?_,?_,?_,?_⟩
  · exact unit_edge_of_two_corners inside sy ir U ∅ (Finset.empty_subset _) A ha
      (Finset.notMem_empty _) (Finset.singleton_subset_iff.mpr ha) x y a rfl xy first second
  · exact unit_edge_of_two_corners inside sy ir U {A} (Finset.singleton_subset_iff.mpr ha) B hb
      (by simpa only [Finset.mem_singleton] using distinct.symm) upper y w b rfl yw second fourth'
  · exact unit_edge_of_two_corners inside sy ir U ∅ (Finset.empty_subset _) B hb
      (Finset.notMem_empty _) (Finset.singleton_subset_iff.mpr hb) x z b rfl xz first third
  · exact unit_edge_of_two_corners inside sy ir U {B} (Finset.singleton_subset_iff.mpr hb) A ha
      (by simpa only [Finset.mem_singleton] using distinct) all z w a rfl zw third fourth

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes.positive_square_roof
