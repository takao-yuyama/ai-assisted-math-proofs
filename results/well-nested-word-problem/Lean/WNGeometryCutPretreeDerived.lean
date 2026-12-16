import WNGeometryCutPretreeQuotient
import WNGeometryFiniteCutSuccessor
import WNMedianPretreeMarkedInterval

/-! For a relation with convex classes in the direction model, counting
classes of actual cut points and counting vertices in the quotient
interval give the same finiteness test. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X]

private theorem centre_mem_of_separator {a b : X} {p : CutPoint X}
    (sep : p.val ∈ singletonSeparators a b) :
    boundaryPoint p.val ∈ (pretree (X := X)).interval (boundaryPoint a) (boundaryPoint b) := by
  obtain ⟨A, l, r⟩ := sep
  have apart : a ≠ b := fun e => r (e ▸
    (show a ∈ A.left ∪ A.right from A.cover ▸ mem_univ _).resolve_right l)
  exact Pretree.Point.center_between (boundaryPoint p.val) (boundaryPoint_center p)
    ((pointValue_different_iff apart p).mpr (Or.inr (Or.inr ⟨A, l, r⟩)))

private theorem centre_mem_imp_separator {a b : X} {p : CutPoint X}
    (inside : boundaryPoint p.val ∈ (pretree (X := X)).interval (boundaryPoint a) (boundaryPoint b)) :
    p.val = a ∨ p.val = b ∨ p.val ∈ singletonSeparators a b := by
  classical
  by_cases l : p.val = a
  · exact Or.inl l
  by_cases r : p.val = b
  · exact Or.inr (Or.inl r)
  have different : pointValue a p ≠ pointValue b p := by
    intro eq
    have row := (inside p).1 eq
    change (boundaryPoint p.val).val p = pointValue a p at row
    rw [boundaryPoint_center] at row
    simp [pointValue, Ne.symm l] at row
  have apart : a ≠ b := fun eq => different (congrArg (fun x => pointValue x p) eq)
  exact (pointValue_different_iff apart p).mp different

variable [CompactSpace X]

theorem derived_on_boundary_iff (R : Setoid X) (above : finiteCutSetoid X ≤ R)
    (full : (pretree (X := X)).Full (lifted R above)) (a b : X) :
    ((pretree (X := X)).derived (lifted R above) full).r (boundaryPoint a) (boundaryPoint b) ↔
      (finiteCutSuccessor R).r a b := by
  classical
  let T := pretree (X := X)
  let L := lifted R above
  let Q := T.quotient L full
  let q := Quotient.mk L
  let U := T.interval (boundaryPoint a) (boundaryPoint b)
  let A := q (boundaryPoint a)
  let B := q (boundaryPoint b)
  let marked := {v : Quotient L | ∃ p : CutPoint X, boundaryPoint p.val ∈ U ∧ q (boundaryPoint p.val) = v}
  have interval : Q.interval A B = q '' U := T.quotient_interval L full _ _
  change (Q.interval A B).Finite ↔ (Quotient.mk R '' singletonSeparators a b).Finite
  constructor
  · intro fin
    apply Set.Finite.of_finite_image (f := quotientBoundary R above) _
      (bijective_quotientBoundary R above).injective.injOn
    apply fin.subset
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨D, dL, dR⟩ := hp
    let c : CutPoint X := ⟨p, ⟨D⟩⟩
    rw [interval]
    exact mem_image_of_mem q (centre_mem_of_separator (p := c) ⟨D, dL, dR⟩)
  · intro fin
    have hasMarks : marked.Finite := by
      apply (((fin.insert (Quotient.mk R b)).insert (Quotient.mk R a)).image
        (quotientBoundary R above)).subset
      rintro _ ⟨p, inI, rfl⟩
      refine ⟨Quotient.mk R p.val, ?_, rfl⟩
      rcases centre_mem_imp_separator inI with l | r | middle
      · exact Or.inl (congrArg (Quotient.mk R) l)
      · exact Or.inr (Or.inl (congrArg (Quotient.mk R) r))
      · exact Or.inr (Or.inr (mem_image_of_mem _ middle))
    apply Q.finite_interval_of_marks A B marked hasMarks
    intro u v hu hv _ _ different
    rw [interval] at hu hv
    obtain ⟨u, uIn, rfl⟩ := hu
    obtain ⟨v, vIn, rfl⟩ := hv
    obtain ⟨p, diff⟩ : ∃ p : CutPoint X, u.val p ≠ v.val p := by
      by_contra no
      push Not at no
      exact different (congrArg q (Subtype.ext (funext no)))
    have sep : boundaryPoint p.val ∈ T.interval u v :=
      Pretree.Point.center_between (boundaryPoint p.val) (boundaryPoint_center p) diff
    have sub : T.interval u v ⊆ U := T.interval_subset_of_endpoints uIn vIn
    refine ⟨q (boundaryPoint p.val), ⟨p, sub sep, rfl⟩, ?_⟩
    exact mem_image_of_mem q sep

theorem derived_lifted_eq (R : Setoid X) (above : finiteCutSetoid X ≤ R)
    (full : (pretree (X := X)).Full (lifted R above))
    (nextAbove : finiteCutSetoid X ≤ finiteCutSuccessor R) :
    lifted (finiteCutSuccessor R) nextAbove = (pretree (X := X)).derived (lifted R above) full := by
  let T := pretree (X := X)
  exact lifted_eq_of_boundary _ _ _ ((finiteInterval_le_lifted R above).trans (T.le_derived _ full))
    (derived_on_boundary_iff R above full)

theorem successor_lift_full (R : Setoid X) (above : finiteCutSetoid X ≤ R)
    (full : (pretree (X := X)).Full (lifted R above))
    (nextAbove : finiteCutSetoid X ≤ finiteCutSuccessor R) :
    (pretree (X := X)).Full (lifted (finiteCutSuccessor R) nextAbove) := by
  rw [derived_lifted_eq R above full nextAbove]
  exact (pretree (X := X)).derived_full _ full

#print axioms derived_on_boundary_iff
#print axioms successor_lift_full
end WellNestedWordProblem.Geometry.RayBoundary.CutTree
