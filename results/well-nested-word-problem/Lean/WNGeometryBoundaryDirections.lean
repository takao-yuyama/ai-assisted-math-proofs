import WNCoherentDirections
import WNGeometryCutRelationMaximal

/-! Model the cut points of a connected space by coherent directions.
A direction at a cut point records the side of every one-point cut. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

variable {X : Type} [TopologicalSpace X]

abbrev CutPoint (X : Type) [TopologicalSpace X] := {p : X // Nonempty (SingletonCut p)}
abbrev Puncture (p : X) := {x : X // x ≠ p}

def directionSetoid (p : X) : Setoid (Puncture p) where
  r x y := ∀ A : SingletonCut p, (x.val ∈ A.left ↔ y.val ∈ A.left)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h A => (h A).symm, fun h k A => (h A).trans (k A)⟩

abbrev Direction (p : X) := Quotient (directionSetoid p)

def directionOf {p : X} (x : Puncture p) : Direction p :=
  Quotient.mk _ x

private theorem mem_left_of_open_left {p x : X} (A : SingletonCut p) (h : x ∈ A.rightᶜ) : x ∈ A.left :=
  (show x ∈ A.left ∪ A.right from A.cover ▸ mem_univ x).resolve_right h

private theorem open_left_of_mem_left {p x : X} (A : SingletonCut p) (ne : x ≠ p)
    (h : x ∈ A.left) : x ∈ A.rightᶜ := by
  intro inR
  exact ne (show x ∈ ({p} : Set X) from A.seam ▸ (show x ∈ A.left ∩ A.right from ⟨h, inR⟩))

theorem direction_ne_iff_separates {p : X} (x y : Puncture p) :
    directionOf x ≠ directionOf y ↔ p ∈ singletonSeparators x.val y.val := by
  classical
  constructor
  · intro diff
    by_contra no
    apply diff
    apply Quotient.sound
    intro A
    constructor
    · intro xl
      by_contra yl
      exact no ⟨A, open_left_of_mem_left A x.property xl, yl⟩
    · intro yl
      by_contra xl
      exact no ⟨A.swap, xl, open_left_of_mem_left A y.property yl⟩
  · rintro ⟨A, first, last⟩ same
    have h : (directionSetoid p).r x y := Quotient.exact same
    exact last ((h A).mp (mem_left_of_open_left A first))

/-- The direction at one cut point facing another one. -/
def toward ⦃p q : CutPoint X⦄ (ne : p ≠ q) : Direction p.val :=
  directionOf ⟨q.val, fun h => ne (Subtype.ext h.symm)⟩

abbrev Completion (X : Type) [TopologicalSpace X] := Point (toward (X := X))

noncomputable def pointValue (x : X) (p : CutPoint X) : Option (Direction p.val) := by
  classical
  exact if h : x = p.val then none else some (directionOf ⟨x, h⟩)

private theorem not_mutual_separators [ConnectedSpace X] {x p q : X}
    (hp : p ∈ singletonSeparators x q) (hq : q ∈ singletonSeparators x p) : False := by
  obtain ⟨A, _, right⟩ := separators_of_subinterval hp hq
  have both : q ∈ A.left ∩ A.right := A.seam ▸ mem_singleton _
  exact right both.1

noncomputable def boundaryPoint [ConnectedSpace X] (x : X) : Completion X :=
  ⟨pointValue x, by
    intro p q ne
    classical
    have differ : p.val ≠ q.val := fun e => ne (Subtype.ext e)
    by_cases xp : x = p.val
    · exact Or.inr (by simp [pointValue, xp, differ, toward])
    by_cases xq : x = q.val
    · exact Or.inl (by simp [pointValue, xq, differ.symm, toward])
    simp only [pointValue, dite_eq_right xp, dite_eq_right xq]
    by_contra no
    have hp : p.val ∈ singletonSeparators x q.val :=
      (direction_ne_iff_separates (p := p.val) ⟨x, xp⟩ ⟨q.val, differ.symm⟩).mp
        (fun eq => no (Or.inl (congrArg some eq)))
    have hq : q.val ∈ singletonSeparators x p.val :=
      (direction_ne_iff_separates (p := q.val) ⟨x, xq⟩ ⟨p.val, differ⟩).mp
        (fun eq => no (Or.inr (congrArg some eq)))
    exact not_mutual_separators hp hq⟩

@[simp] theorem boundaryPoint_value [ConnectedSpace X] (x : X) (p : CutPoint X) :
    (boundaryPoint x).val p = pointValue x p := rfl

@[simp] theorem boundaryPoint_center [ConnectedSpace X] (p : CutPoint X) :
    (boundaryPoint p.val).val p = none := by
  simp [pointValue]

theorem pointValue_different_iff {x y : X} (ne : x ≠ y) (p : CutPoint X) :
    pointValue x p ≠ pointValue y p ↔
      p.val = x ∨ p.val = y ∨ p.val ∈ singletonSeparators x y := by
  classical
  by_cases xp : x = p.val
  · have yp : y ≠ p.val := fun e => ne (xp.trans e.symm)
    simp [pointValue, xp, yp]
  by_cases yp : y = p.val
  · simp [pointValue, xp, yp]
  simpa [pointValue, xp, yp, Ne.symm xp, Ne.symm yp] using
    direction_ne_iff_separates (p := p.val) ⟨x, xp⟩ ⟨y, yp⟩

theorem finite_boundary_interval_iff [ConnectedSpace X] (x y : X) :
    (Point.interval toward (boundaryPoint x) (boundaryPoint y)).Finite ↔
      (singletonSeparators x y).Finite := by
  rw [Point.finite_interval_iff (fun p : CutPoint X => boundaryPoint p.val) boundaryPoint_center]
  by_cases same : x = y
  · subst y
    exact ⟨fun _ => (finiteCutSetoid X).refl x, fun _ => by simp⟩
  constructor
  · intro fin
    apply (fin.image Subtype.val).subset
    intro p sep
    obtain ⟨A, l, r⟩ := sep
    let c : CutPoint X := ⟨p, ⟨A⟩⟩
    exact ⟨c, (pointValue_different_iff same c).mpr (Or.inr (Or.inr ⟨A, l, r⟩)), rfl⟩
  · intro fin
    apply (((fin.insert y).insert x).preimage
      (f := (Subtype.val : CutPoint X → X)) Subtype.val_injective.injOn).subset
    intro p diff
    exact (pointValue_different_iff same p).mp diff

#print axioms direction_ne_iff_separates
#print axioms boundaryPoint
#print axioms finite_boundary_interval_iff

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
