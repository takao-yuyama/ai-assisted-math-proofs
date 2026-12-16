import WNMedianPretree
import Mathlib.Data.Fintype.Pi

namespace WellNestedWordProblem.Pretree.MedianPretree

open Set

variable {V : Type*} (T : MedianPretree V)

theorem interval_subset_of_endpoints {a b x y : V}
    (xIn : x ∈ T.interval a b) (yIn : y ∈ T.interval a b) :
    T.interval x y ⊆ T.interval a b := by
  apply (T.triangle x a y).trans
  rw [T.symm x a]
  exact union_subset (T.initial_subset xIn) (T.initial_subset yIn)

theorem adjacent_intervals_inter {a b c : V} (inside : b ∈ T.interval a c) :
    T.interval a b ∩ T.interval b c = {b} := by
  ext v
  constructor
  · rintro ⟨left, right⟩
    have vIn := T.initial_subset inside left
    have bIn := inside
    rw [T.split vIn] at bIn
    rcases bIn with first | last
    · exact T.antisymm left first
    · exact T.antisymm (T.symm b c ▸ right) (T.symm v c ▸ last)
  · rintro rfl
    exact ⟨T.right _ _, T.left _ _⟩

/-- A finite set of marked vertices forces a finite interval if it meets the
segment between every pair of different unmarked vertices in the interval.
The unmarked vertices have different subsets of marks on their initial
segments. -/
theorem finite_interval_of_marks (a b : V) (marks : Set V) (fin : marks.Finite)
    (detect : ∀ ⦃u v : V⦄, u ∈ T.interval a b → v ∈ T.interval a b →
      u ∉ marks → v ∉ marks → u ≠ v → ∃ r ∈ marks, r ∈ T.interval u v) :
    (T.interval a b).Finite := by
  classical
  let W := T.interval a b \ marks
  let _ : Finite marks := fin.to_subtype
  let _ : Fintype marks := Fintype.ofFinite _
  let f (u : W) (r : marks) : Bool := decide (r.val ∈ T.interval a u.val)
  have separated (u v : W) (ne : u.val ≠ v.val) (uv : u.val ∈ T.interval a v.val) :
      f u ≠ f v := by
    obtain ⟨r, rm, interval⟩ := detect u.property.1 v.property.1 u.property.2 v.property.2 ne
    have rv : r ∈ T.interval a v.val := T.terminal_subset uv interval
    have ru : r ∉ T.interval a u.val := by
      intro before
      have single : r ∈ ({u.val} : Set V) :=
        T.adjacent_intervals_inter uv ▸ (show r ∈ T.interval a u.val ∩ T.interval u.val v.val from
          ⟨before, interval⟩)
      exact u.property.2 ((show r = u.val from single) ▸ rm)
    intro eq
    have clash := congrFun eq (⟨r, rm⟩ : marks)
    simp [f, ru, rv] at clash
  have fInj : Function.Injective f := by
    intro u v eq
    apply Subtype.ext
    by_contra ne
    rcases T.linear u.property.1 v.property.1 with uv | vu
    · exact separated u v ne uv eq
    · exact separated v u (Ne.symm ne) vu eq.symm
  have unmarked : W.Finite := Set.finite_coe_iff.mp (Finite.of_injective f fInj)
  exact (fin.union unmarked).subset (fun x inI => by
    by_cases h : x ∈ marks
    · exact Or.inl h
    · exact Or.inr ⟨inI, h⟩)

#print axioms interval_subset_of_endpoints
#print axioms finite_interval_of_marks
end WellNestedWordProblem.Pretree.MedianPretree
