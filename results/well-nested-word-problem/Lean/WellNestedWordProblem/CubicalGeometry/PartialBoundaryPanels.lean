import WellNestedWordProblem.CubicalGeometry.PartialSheetDevelopments
import WellNestedWordProblem.CubicalGeometry.BoundaryColorContinuation

/-! At a higher-colour seam, the opposite facet of a square is
absent from the partial cover exactly when the original facet
is absent. Its lower boundary type is preserved by the seam. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {V U : Type} {B : Graded V}

def PartialChamberSheets.MissingAt (P : PartialChamberSheets B U)
    (x y : V) (s : U) : Prop :=
  ∀ t,P.edge x y s t → False

theorem PartialChamberSheets.missing_parallel_across_lifted_square (P : PartialChamberSheets B U)
    {x y z w : V} {s s' : U}
    (xy : B.edge x y) (xz : B.edge x z) (yw : B.edge y w) (zw : B.edge z w)
    (different : y≠z) (diag : x≠w) (glued : P.edge x y s s') :
    P.MissingAt x z s ↔ P.MissingAt y w s' := by
  constructor
  · intro missing v across
    have return_ := (P.inverse xy _ _).mp glued
    obtain ⟨t,along,_⟩ := P.square (B.symm xy) xz yw (B.symm zw)
      diag different (s:=s') return_ across
    exact missing t along
  · intro missing v across
    obtain ⟨t,along,_⟩ := P.square xy yw xz zw different diag glued across
    exact missing t along

end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {V U W : Type} {B : Graded V}

theorem higher_color_square_continues_lower_boundary
    (P : PartialChamberSheets B U) (N : W→Finset W) (k : ℕ)
    (paint : V→U→W→Fin (k+1)) (joining marked : W)
    (close : marked∈N joining)
    {x y z w : V} {s s' : U}
    (xy : B.edge x y) (xz : B.edge x z) (yw : B.edge y w) (zw : B.edge z w)
    (different : y≠z) (diag : x≠w) (glued : P.edge x y s s')
    (higher : paint x s marked<paint x s joining)
    (matched : Same N k (paint x s) (paint y s') joining)
    (boundary : P.MissingAt x z s) :
    P.MissingAt y w s' ∧ Same N k (paint x s) (paint y s') marked :=
  ⟨(P.missing_parallel_across_lifted_square xy xz yw zw different diag glued).mp boundary,
    same_type_passes_to_lower_color N k _ _ joining marked close higher matched⟩

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.higher_color_square_continues_lower_boundary
