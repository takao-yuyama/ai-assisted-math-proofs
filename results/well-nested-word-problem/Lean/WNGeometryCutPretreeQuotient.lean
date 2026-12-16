import WNCoherentPretree
import WNGeometryDirectionRealization
import WNMedianPretreeQuotient

/-! The abstract adjacency forest and its quotients are attached to the
actual boundary points. A relation coarser than finite-cut separation
can be transported to the coherent direction model. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X]

noncomputable abbrev pretree : MedianPretree (Completion X) := Point.medianPretree toward

theorem boundary_connected_component_iff (a b : X) :
    (pretree (X := X)).graph.Reachable (boundaryPoint a) (boundaryPoint b) ↔
      (finiteCutSetoid X).r a b :=
  ((pretree (X := X)).reachable_iff_finite_interval _ _).trans (finite_boundary_interval_iff a b)

theorem boundary_component_isTree (a : X) :
    ((pretree (X := X)).graph.induce
      {b | ((pretree (X := X)).interval (boundaryPoint a) b).Finite}).IsTree :=
  (pretree (X := X)).finite_interval_class_isTree (boundaryPoint a)

variable [CompactSpace X]

/-- Lift an equivalence relation on the continuum using representatives
from the finite-interval classes in the coherent model. -/
def lifted (R : Setoid X) (above : finiteCutSetoid X ≤ R) : Setoid (Completion X) where
  r u v := ∃ x y : X,
    (pretree (X := X)).finiteInterval.r u (boundaryPoint x) ∧
    (pretree (X := X)).finiteInterval.r v (boundaryPoint y) ∧ R.r x y
  iseqv := by
    let Q := (pretree (X := X)).finiteInterval
    constructor
    · intro u
      obtain ⟨x, fin, _⟩ := exists_boundary_representative u
      exact ⟨x, x, fin, fin, R.refl x⟩
    · rintro u v ⟨x, y, a, b, same⟩
      exact ⟨y, x, b, a, R.symm same⟩
    · rintro u v w ⟨x, y, ux, vy, xy⟩ ⟨z, t, vz, wt, zt⟩
      have small := Q.trans (Q.symm vy) vz
      have yz : R.r y z := above ((finite_boundary_interval_iff y z).mp small)
      exact ⟨x, t, ux, wt, R.trans xy (R.trans yz zt)⟩

theorem finiteInterval_le_lifted (R : Setoid X) (above : finiteCutSetoid X ≤ R) :
    (pretree (X := X)).finiteInterval ≤ lifted R above := by
  intro a b hab
  obtain ⟨x, fin, _⟩ := exists_boundary_representative a
  let Q := (pretree (X := X)).finiteInterval
  exact ⟨x, x, fin, Q.trans (Q.symm hab) fin, R.refl _⟩

theorem lifted_on_boundary (R : Setoid X) (above : finiteCutSetoid X ≤ R) (a b : X) :
    (lifted R above).r (boundaryPoint a) (boundaryPoint b) ↔ R.r a b := by
  constructor
  · rintro ⟨x, y, aSmall, bSmall, related⟩
    exact R.trans (above ((finite_boundary_interval_iff a x).mp aSmall))
      (R.trans related (R.symm (above ((finite_boundary_interval_iff b y).mp bSmall))))
  · intro h
    let Q := (pretree (X := X)).finiteInterval
    exact ⟨a, b, Q.refl _, Q.refl _, h⟩

noncomputable def quotientBoundary (R : Setoid X) (above : finiteCutSetoid X ≤ R) :
    Quotient R → Quotient (lifted R above) :=
  Quotient.map boundaryPoint (fun {x y} h => (lifted_on_boundary R above x y).mpr h)

theorem bijective_quotientBoundary (R : Setoid X) (above : finiteCutSetoid X ≤ R) :
    Function.Bijective (quotientBoundary R above) := by
  constructor
  · intro a b eq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((lifted_on_boundary R above a b).mp (Quotient.exact eq))
  · intro v
    obtain ⟨v, rfl⟩ := Quotient.exists_rep v
    obtain ⟨x, same, _⟩ := exists_boundary_representative v
    refine ⟨Quotient.mk R x, Quotient.sound ?_⟩
    exact (lifted R above).symm (finiteInterval_le_lifted R above same)

theorem lifted_between_centers (R : Setoid X) (above : finiteCutSetoid X ≤ R)
    (convex : (pretree (X := X)).Full (lifted R above)) : CutConvex R := by
  intro a b p h hSep
  obtain ⟨A, l, r⟩ := hSep
  let q : CutPoint X := ⟨p, ⟨A⟩⟩
  have apart : a ≠ b := fun e => r (e ▸
    (show a ∈ A.left ∪ A.right from A.cover ▸ mem_univ _).resolve_right l)
  have diff : pointValue a q ≠ pointValue b q :=
    (pointValue_different_iff apart q).mpr (Or.inr (Or.inr ⟨A, l, r⟩))
  have hit : (boundaryPoint p).val q = none := boundaryPoint_center q
  have inside : (boundaryPoint p) ∈ (pretree (X := X)).interval (boundaryPoint a) (boundaryPoint b) :=
    Pretree.Point.center_between (boundaryPoint p) hit diff
  exact (lifted_on_boundary R above a p).mp
    (convex ((lifted_on_boundary R above a b).mpr h) inside)

/-- A relation coarser than finite intervals is determined by its
restriction to actual boundary points. -/
theorem lifted_eq_of_boundary (R : Setoid X) (above : finiteCutSetoid X ≤ R)
    (S : Setoid (Completion X)) (base : (pretree (X := X)).finiteInterval ≤ S)
    (restrict : ∀ x y, S.r (boundaryPoint x) (boundaryPoint y) ↔ R.r x y) :
    lifted R above = S := by
  apply le_antisymm
  · rintro u v ⟨x, y, ux, vy, h⟩
    exact S.trans (base ux) (S.trans ((restrict x y).mpr h) (S.symm (base vy)))
  · intro u v h
    obtain ⟨x, ux, _⟩ := exists_boundary_representative u
    obtain ⟨y, vy, _⟩ := exists_boundary_representative v
    exact ⟨x, y, ux, vy, (restrict x y).mp (S.trans (S.symm (base ux)) (S.trans h (base vy)))⟩

theorem finite_cut_lift_full :
    (pretree (X := X)).Full (lifted (finiteCutSetoid X) le_rfl) := by
  let T := pretree (X := X)
  have same : lifted (finiteCutSetoid X) le_rfl = T.finiteInterval :=
    lifted_eq_of_boundary (finiteCutSetoid X) le_rfl T.finiteInterval le_rfl
      (fun x y => finite_boundary_interval_iff x y)
  rw [same]
  intro a b c finite middle
  exact finite.subset (T.initial_subset middle)

#print axioms lifted_eq_of_boundary
#print axioms finite_cut_lift_full
#print axioms boundary_connected_component_iff
#print axioms boundary_component_isTree
#print axioms lifted_on_boundary
#print axioms bijective_quotientBoundary
#print axioms lifted_between_centers

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
