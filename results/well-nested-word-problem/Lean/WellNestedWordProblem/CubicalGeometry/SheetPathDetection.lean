import WellNestedWordProblem.CubicalGeometry.ChamberMonodromy
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-! A compatible finite sheet action detects an element as soon as
transport along a path from a vertex to its translate detects it.
The element is allowed to permute all vertices of its fixed cell. -/

namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {V G A : Type} [Group G] [Group A] [MulAction G V]

def Graded.walkGraph (B : Graded V) : SimpleGraph V where
  Adj := B.edge
  symm := ⟨fun _ _ h => B.symm h⟩
  loopless := ⟨fun x h => by
    have step := B.layers h
    omega⟩

/-- The product starts at the first vertex and follows the orientation
of each edge of the walk. -/
def walkProduct (B : Graded V) (edge : V → V → A) :
    {x y : V} → B.walkGraph.Walk x y → A
  | _, _, .nil => 1
  | x, _, .cons (v := y) _ p => edge x y * walkProduct B edge p

theorem integrate_walk (B : Graded V) (edge : V → V → A) (closed : Closed B edge)
    {x y : V} (p : B.walkGraph.Walk x y) :
    potential B edge x * walkProduct B edge p = potential B edge y := by
  induction p with
  | nil => rw [walkProduct,mul_one]
  | cons xy tail ih =>
    rw [walkProduct,←mul_assoc,integrate B edge closed xy,ih]

/-- The product around the action and a path detects the element in
the global representation. -/
theorem detect_of_sheet_path (B : Graded V) (o : V) (uniqueRoot : ∀ x,B.level x = 0 → x = o)
    (move : ∀ g : G, ∀ {x y : V}, B.edge x y → B.edge (g • x) (g • y))
    (D : ChamberSheets B G A) [Finite A] (g : G) (x : V)
    (p : B.walkGraph.Walk x (g • x)) (nontrivial : walkProduct B D.edge p * D.act g x ≠ 1) :
    ∃ N : FiniteIndexNormalSubgroup G, g ∉ N := by
  obtain ⟨ρ,reads⟩ := sheet_representation B o uniqueRoot move D
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker,fun inside => nontrivial ?_⟩
  have unit : ρ g = 1 := inside
  rw [reads g x] at unit
  apply mul_left_cancel (a := potential B D.edge x)
  rw [mul_one,←mul_assoc,integrate_walk B D.edge D.closed p]
  exact mul_inv_eq_one.mp unit

end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.integrate_walk
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.detect_of_sheet_path
