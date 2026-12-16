import WellNestedWordProblem.CubicalGeometry.SalvettiWallLabels

/-! A finite quotient of the oriented walls provides Salvetti
labels once it separates distinct incident walls and preserves
which incident pairs complete squares. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A Q : Type} [GroupLaw A] [Finite Q] {seeds : List (Set A)}

abbrev OrientedWalls (seeds : List (Set A)) := {U : Set A // U∈orbits seeds}

def oppositeWall (w : OrientedWalls seeds) : OrientedWalls seeds := ⟨w.valᶜ,closed_compl _ w.property⟩

def edgeWall {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) : OrientedWalls seeds :=
  ⟨discardedHalfspace e,x.val.contained (discarded_mem_of_edge e).1⟩

variable (read : OrientedWalls seeds→Q) (op : Q→Q)

def edgeWallPair {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) : Sym2 Q :=
  s(read (edgeWall e),op (read (edgeWall e)))

def finiteWallLabel (U : Set A) : Option (Sym2 Q) := by
  classical
  exact if h : U∈orbits seeds then some s(read ⟨U,h⟩,op (read ⟨U,h⟩)) else none

def quotientWallSign (q : Q) : Bool := by
  classical
  let _ := Fintype.ofFinite Q
  exact decide (Fintype.equivFin Q q < Fintype.equivFin Q (op q))

theorem quotientWallSign_opposite (twice : Function.Involutive op) (different : ∀ q,op q≠q)
    (q : Q) : quotientWallSign op (op q)= !quotientWallSign op q := by
  classical
  let _ := Fintype.ofFinite Q
  let rank := Fintype.equivFin Q
  change decide (rank (op q)<rank (op (op q))) = !decide (rank q<rank (op q))
  rw [twice q]
  have neq : rank q≠rank (op q) := fun h => different q (rank.injective h).symm
  rcases lt_or_gt_of_ne neq with h|h
  · simp [h,not_lt_of_gt h]
  · simp [h,not_lt_of_gt h]

def finiteWallSign (U : Set A) : Bool := by
  classical
  exact if h : U∈orbits seeds then quotientWallSign op (read ⟨U,h⟩) else false

omit [Finite Q] in
theorem finite_label_of_edge {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
    finiteWallLabel read op (discardedHalfspace e)=some (edgeWallPair read op e) := by
  classical
  have yes : discardedHalfspace e∈orbits seeds := (edgeWall e).property
  simp only [finiteWallLabel,dite_eq_left yes,edgeWallPair,edgeWall]

def finiteCrossingLabels (a b : Option (Sym2 Q)) : Prop :=
  ∃ (x y z w : Vertices seeds) (xy : (dualGraph seeds).Adj x.val y.val) (xz : (dualGraph seeds).Adj x.val z.val),
    (dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ y≠z ∧ x≠w ∧
      a=some (edgeWallPair read op xy) ∧ b=some (edgeWallPair read op xz)

omit [Finite Q] in
theorem finite_crossing_labels_symmetric (a b : Option (Sym2 Q)) :
    finiteCrossingLabels read op a b → finiteCrossingLabels read op b a := by
  rintro ⟨x,y,z,w,xy,xz,yw,zw,diff,diag,ae,be⟩
  exact ⟨x,z,y,w,xz,xy,zw,yw,diff.symm,diag,be,ae⟩

variable (incident : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
  (xz : (dualGraph seeds).Adj x.val z.val), y≠z → edgeWallPair read op xy≠edgeWallPair read op xz)

omit [Finite Q] in
include incident in
theorem finite_crossing_labels_irrefl (a : Option (Sym2 Q)) : ¬finiteCrossingLabels read op a a := by
  rintro ⟨x,y,z,w,xy,xz,_,_,diff,_,first,second⟩
  exact incident xy xz diff (Option.some.inj (first.symm.trans second))

variable (twice : Function.Involutive op) (different : ∀ q,op q≠q)
variable (opposite : ∀ w,read (oppositeWall w)=op (read w))

def salvettiLabelsOfFiniteProjection
    (preservesSquares : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val),
      finiteCrossingLabels read op (some (edgeWallPair read op xy)) (some (edgeWallPair read op xz)) →
      ∃ w : Vertices seeds,(dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ x≠w) :
    SalvettiWallLabels seeds (finiteCrossingLabels read op) where
  label := finiteWallLabel read op
  sign := finiteWallSign read op
  label_compl := by
    intro U h
    classical
    simp only [finiteWallLabel,dite_eq_left h,dite_eq_left (closed_compl _ h),
      show read ⟨Uᶜ,closed_compl _ h⟩=op (read ⟨U,h⟩) from opposite ⟨U,h⟩,
      twice _,Sym2.eq_swap]
  sign_compl := by
    intro U h
    classical
    simp only [finiteWallSign,dite_eq_left h,dite_eq_left (closed_compl _ h),
      show read ⟨Uᶜ,closed_compl _ h⟩=op (read ⟨U,h⟩) from opposite ⟨U,h⟩]
    exact quotientWallSign_opposite op twice different _
  unique_direction := by
    intro x y z e f same _
    by_contra ne
    rw [finite_label_of_edge read op e,finite_label_of_edge read op f] at same
    exact incident e f ne (Option.some.inj same)
  fill_corner := by
    intro x y z e f found
    rw [finite_label_of_edge read op e,finite_label_of_edge read op f] at found
    exact preservesSquares e f found
  square_commutes := by
    intro x y z w xy xz yw zw diff diag
    rw [finite_label_of_edge read op xy,finite_label_of_edge read op xz]
    exact ⟨x,y,z,w,xy,xz,yw,zw,diff,diag,rfl,rfl⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.salvettiLabelsOfFiniteProjection
