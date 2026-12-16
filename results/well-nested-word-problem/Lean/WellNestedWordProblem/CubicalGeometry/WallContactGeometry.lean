import WellNestedWordProblem.CubicalGeometry.CrossingWallCorners
import WellNestedWordProblem.CubicalGeometry.FiniteWallLabelProjection
import WellNestedWordProblem.CubicalGeometry.FillingOrbitSquares

/-! Wall contacts and crossing are computed on the halfspaces
themselves. Completing a corner therefore survives changing its
vertex as long as its oriented wall pair is preserved. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}

@[instance_reducible] def orientedWallAction (seeds : List (Set A)) : MulAction A (OrientedWalls seeds) where
  smul g U := ⟨shifted g U.val,shift_orbit seeds g U.property⟩
  one_smul U := Subtype.ext (shift_one U.val)
  mul_smul g h U := Subtype.ext (shift_shift g h U.val).symm

theorem opposite_wall_twice (w : OrientedWalls seeds) : oppositeWall (oppositeWall w)=w :=
  Subtype.ext (compl_compl _)

theorem opposite_wall_ne (w : OrientedWalls seeds) : oppositeWall w≠w := by
  intro e
  have valEq : w.valᶜ=w.val := congrArg Subtype.val e
  have impossible : (1 : A)∈w.valᶜ ↔ (1 : A)∈w.val := by rw [valEq]
  change ¬((1 : A)∈w.val) ↔ (1 : A)∈w.val at impossible
  tauto

theorem opposite_wall_move (g : A) (w : OrientedWalls seeds) :
    letI := orientedWallAction seeds
    oppositeWall (g • w)=g • oppositeWall w :=
  Subtype.ext (shifted_compl g w.val).symm

theorem edge_wall_through_translation (disc : Discrete seeds) (g : A) {x y : Vertices seeds}
    (e : (dualGraph seeds).Adj x.val y.val) :
    letI := orientedWallAction seeds
    letI := vertexAction disc
    edgeWall (show (dualGraph seeds).Adj (g • x).val (g • y).val from translate_edge g e)=g • edgeWall e := by
  apply Subtype.ext
  change discardedHalfspace (translate_edge g e)=shifted g (discardedHalfspace e)
  apply discarded_of_difference (translate_edge g e)
  · change shifted g⁻¹ (shifted g (discardedHalfspace e))∈x.val.chosen
    rw [shift_inv_shift]
    exact (discarded_mem_of_edge e).1
  · change shifted g⁻¹ (shifted g (discardedHalfspace e))∉y.val.chosen
    rw [shift_inv_shift]
    exact (discarded_mem_of_edge e).2

def WallCrosses (U V : OrientedWalls seeds) : Prop :=
  (U.val∩V.val).Nonempty ∧ (U.val∩V.valᶜ).Nonempty ∧
    (U.valᶜ∩V.val).Nonempty ∧ (U.valᶜ∩V.valᶜ).Nonempty

theorem wall_crosses_flip_left (U V : OrientedWalls seeds) : WallCrosses (oppositeWall U) V ↔ WallCrosses U V := by
  simp only [WallCrosses,oppositeWall,compl_compl]
  tauto

theorem wall_crosses_flip_right (U V : OrientedWalls seeds) : WallCrosses U (oppositeWall V) ↔ WallCrosses U V := by
  simp only [WallCrosses,oppositeWall,compl_compl]
  tauto

theorem wall_crosses_shift (g : A) (U V : OrientedWalls seeds) :
    letI := orientedWallAction seeds
    WallCrosses (g • U) (g • V) ↔ WallCrosses U V := by
  let _ := orientedWallAction seeds
  have shift_hits (S T : Set A) : (shifted g S∩shifted g T).Nonempty ↔ (S∩T).Nonempty := by
    constructor
    · rintro ⟨x,xS,xT⟩
      exact ⟨g⁻¹*x,xS,xT⟩
    · rintro ⟨x,xS,xT⟩
      exact ⟨g*x,by change g⁻¹*(g*x)∈S;simpa only [inv_mul_cancel_left] using xS,
        by change g⁻¹*(g*x)∈T;simpa only [inv_mul_cancel_left] using xT⟩
  change ((shifted g U.val∩shifted g V.val).Nonempty ∧
    (shifted g U.val∩(shifted g V.val)ᶜ).Nonempty ∧
    ((shifted g U.val)ᶜ∩shifted g V.val).Nonempty ∧
    ((shifted g U.val)ᶜ∩(shifted g V.val)ᶜ).Nonempty) ↔ _
  simp only [←shifted_compl,shift_hits,WallCrosses]

theorem walls_at_square_cross {x y z w : Vertices seeds}
    (xy : (dualGraph seeds).Adj x.val y.val) (xz : (dualGraph seeds).Adj x.val z.val)
    (yw : (dualGraph seeds).Adj y.val w.val) (zw : (dualGraph seeds).Adj z.val w.val) (distinct : y≠z) (diag : x≠w) :
    WallCrosses (edgeWall xy) (edgeWall xz) := by
  let U := discardedHalfspace xy
  let V := discardedHalfspace xz
  have chooseU : U∈x.val.chosen := (discarded_mem_of_edge xy).1
  have chooseV : V∈x.val.chosen := (discarded_mem_of_edge xz).1
  have diff : U≠V := by
    intro eq
    apply distinct
    apply Subtype.ext
    apply Orientation.ext_chosen
    ext T
    rw [chosen_after_discard xy T,chosen_after_discard xz T,show discardedHalfspace xy=discardedHalfspace xz from eq]
  have selectY : V∈y.val.chosen := (chosen_after_discard xy V).mpr (.inl ⟨chooseV,diff.symm⟩)
  have selectZ : U∈z.val.chosen := (chosen_after_discard xz U).mpr (.inl ⟨chooseU,diff⟩)
  have chooseY : Uᶜ∈y.val.chosen := (y.val.opposite U (x.val.contained chooseU)).mpr (discarded_mem_of_edge xy).2
  have chooseZ : Vᶜ∈z.val.chosen := (z.val.opposite V (x.val.contained chooseV)).mpr (discarded_mem_of_edge xz).2
  exact ⟨x.val.coherent _ chooseU _ chooseV,z.val.coherent _ selectZ _ chooseZ,
    y.val.coherent _ chooseY _ selectY,opposite_choices_intersect_in_square xy yw xz zw distinct diag⟩

theorem walls_at_corner_fill_if_crossing {x y z : Vertices seeds}
    (xy : (dualGraph seeds).Adj x.val y.val) (xz : (dualGraph seeds).Adj x.val z.val)
    (crossing : WallCrosses (edgeWall xy) (edgeWall xz)) :
    ∃ w : Vertices seeds,(dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ x≠w := by
  apply square_of_intersecting_opposite_choices xy xz _ crossing.2.2.2
  intro equal
  obtain ⟨t,inside,outside⟩ := crossing.2.1
  change t∉discardedHalfspace xz at outside
  change t∈discardedHalfspace xy at inside
  exact outside (equal ▸ inside)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.walls_at_corner_fill_if_crossing
