import WellNestedWordProblem.MalnormalSpecialQuotients.FacePrimitive
import WellNestedWordProblem.CubicalGeometry.SquarePaths

/-! A face order is simply connected when readings can be tracked
on a convex vertex graph with compatible square relations. -/

namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {V A : Type} [Group A] (B : Graded V) (f : V → V → A)

/-- A directed path in the vertex graph with its value. -/
inductive WeightedWalk : V → A → V → Prop
  | nil (x : V) : WeightedWalk x 1 x
  | snoc {x y z : V} {p : A} : WeightedWalk x p y → B.edge y z → WeightedWalk x (p*f y z) z

theorem weighted_integrate (closed : Closed B f) {x y : V} {p : A}
    (walk : WeightedWalk B f x p y) : potential B f x*p = potential B f y := by
  induction walk with
  | nil => rw [mul_one]
  | snoc _ step ih => rw [←mul_assoc,ih,integrate B f closed step]

end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.CubicalGeometry.SquarePaths MulOpposite
noncomputable section

section

variable {C K : Type} [Preorder C] [Group K] (r : Reading C K)

/-- The reading of a directed step represented by two faces of a
common upper cell. Multiplication records forward traversal. -/
def spanRead {x y s : C} (xs : x ≤ s) (ys : y ≤ s) : Kᵐᵒᵖ :=
  op ((r.read ys)⁻¹*r.read xs)

theorem span_read_upper {x y s T : C} (xs : x ≤ s) (ys : y ≤ s) (inc : s ≤ T) :
    spanRead r xs ys = spanRead r (xs.trans inc) (ys.trans inc) := by
  apply unop_injective
  change (r.read ys)⁻¹*r.read xs = (r.read (ys.trans inc))⁻¹*r.read (xs.trans inc)
  rw [r.mul xs inc,r.mul ys inc,mul_inv_rev]
  simp [mul_assoc]

theorem span_read_composes {x y z T : C} (first : x ≤ T) (middle : y ≤ T) (last : z ≤ T) :
    spanRead r first middle * spanRead r middle last = spanRead r first last := by
  apply unop_injective
  change ((r.read last)⁻¹*r.read middle)*((r.read middle)⁻¹*r.read first) =
    (r.read last)⁻¹*r.read first
  simp [mul_assoc]

end

variable {C V : Type} [Preorder C] (B : Graded V)
variable (vertex : V → C) (origin : C → V) (start : ∀ x, vertex (origin x) ≤ x)

/-- Square-compatible readings on the origins of faces give primitives
for all readings on the face order. -/
theorem simple_of_square_tracks
    (tracks : ∀ (K : Type) [Group K] (r : Reading C K),
      ∃ f : V → V → Kᵐᵒᵖ, Closed B f ∧ ∀ x y : C, ∀ h : x ≤ y,
        WeightedWalk B f (origin x) (op ((r.read (start y))⁻¹*r.read h*r.read (start x))) (origin y))
    (root : FreeGroupoid C) : Subsingleton (End root) := by
  apply simple_of_primitives _ root
  intro K inst r
  obtain ⟨f,closed,paths⟩ := tracks K r
  refine ⟨fun x => r.read (start x) * unop (potential B f (origin x)),?_⟩
  intro x y h
  have read := congrArg unop (weighted_integrate B f closed (paths x y h))
  change ((r.read (start y))⁻¹*r.read h*r.read (start x))*unop (potential B f (origin x)) =
    unop (potential B f (origin y)) at read
  calc
    r.read h * (r.read (start x)*unop (potential B f (origin x))) =
      r.read (start y)*(((r.read (start y))⁻¹*r.read h*r.read (start x))*unop (potential B f (origin x))) := by
        simp [mul_assoc]
    _ = r.read (start y)*unop (potential B f (origin y)) := congrArg (r.read (start y)*·) read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials.simple_of_square_tracks
